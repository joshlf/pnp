/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Equiv.List
import Mathlib.Tactic.DeriveEncodable
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Allender–Hemachandra (1992) Lower Bounds for the Low Hierarchy: Extended Low Hierarchy Core

This module establishes the concrete clocked oracle-program foundation, the extended low
hierarchy `EL_k`, and the upper bounds `TALLY ⊆ EL_1 ⊆ EL_2` and `SPARSE ⊆ EL_3` for the
formalization of Eric Allender and Lane A. Hemachandra, *"Lower bounds for the low hierarchy"*,
*Journal of the ACM* **39**(1):234–251 (January 1992), `doi:10.1145/147508.147546`. The extended
low hierarchy and the upper bound `SPARSE ⊆ EL_3` go back to Balcázar, Book, and Schöning,
*"Sparse Sets, Lowness and Highness"*, *SIAM Journal on Computing* **15**(3):739–747 (1986),
`doi:10.1137/0215053`; the low hierarchy `L_k` is due to Schöning, *"A low and a high hierarchy
within NP"*, *Journal of Computer and System Sciences* **27**(1):14–28 (1983),
`doi:10.1016/0022-0000(83)90027-2`.

## Main Components

1. **Words, pairing, tables, and polynomial bounds (Section 1).** Binary words, oracles, the
   disjoint join `A ⊕ B` (`join`), self-delimiting pairing (`pairWord`), packed word tables
   (`packTable`, `tableMem`, `tableAssoc`), tally tables (`tallyGet`), exhaustive word lists
   (`allWords`, `allWordsLe`), and explicit monotone polynomial bounds (`PolyBound`).
2. **Concrete clocked oracle programs (Section 2).** A countable syntactic language
   `OracleProg` of total oracle word transducers: primitive word operations (`PrimOp`), oracle
   query, composition, pairing, a bounded loop (`fold`), an oracle subroutine with failure
   signalling (`handle`), and a clocked universal step (`eval`). Every program carries a
   syntactic polynomial `clock`; the semantics `runProg` returns the output word, the exact
   step count, and the ordered query trace. The core theorems are resource sanity
   (`runProg_bounded`), the clock theorem `runProg_steps_le_clock` (on every oracle the step
   count is bounded by the clock), query-trace congruence (`runProg_oracle_congr`), and the
   reflection fixed point `evTop_eq`, by which the universal step runs the decoded program on
   the current oracle.
3. **Program combinators (Section 3).** Boolean connectives, guards, oracle replacement
   (`withOracle`), and context-parameterized verifiers (`ctxVerifier`).
4. **Relativized classes (Section 4).** `InP`, `InNP`, `InCoNP`, the oracle tower `InSigmaP`,
   `InPiP`, `InPH`, the probabilistic classes `InRP` and `InBPP`, many-one reducibility
   `PolyManyOneRed`, the strict verifier normal form `inNP_iff_strict`, and closure under joins.
5. **The universal `NP` language (Section 5).** `univNPRel S` is `≤_m^p`-complete for `NP^S`
   (`univNPRel_inNP`, `univNPRel_hard`), and `univNP := univNPRel ∅` plays the role of `SAT`.
6. **Extended and relativized low hierarchies (Section 6).** `InEL k A`
   (`Σ_k^{P,A} ⊆ Σ_{k-1}^{P, A ⊕ SAT}`), `InLowRel A k B` (`B ∈ NP^A` and
   `Σ_k^{P, A ⊕ B} ⊆ Σ_k^{P,A}`), monotonicity (`inEL_mono`), `P ⊆ EL_1` (`inP_sub_EL1`), and
   `EL_k ∩ NP = L_k` for `k ≥ 2` (`inEL_inter_NP_eq_lowLevel`).
7. **Horizon agreement (Section 7).** Oracles that agree up to the polynomial query-length
   `horizon` of a strict verifier accept the same inputs (`verifier_agree`).
8. **Flagship Upper Bound 1 (Section 8).** `ah92_tally_subset_EL1_and_EL2`: every tally set
   lies in `EL_1` and `EL_2`.
9. **Flagship Upper Bound 2 (Section 9).** `ah92_sparse_subset_EL3`: every sparse set lies in
   `EL_3`.
10. **The relativized first level (Section 10).** `inLowRel_one_iff`:
    `L_1^A = NP^A ∩ co-NP^A`, through certified oracle simulation (`inNP_of_np_coNP_oracle`).

## Scope Notes

- **Machine model.** Polynomial time is grounded on the program language `OracleProg`. The
  classes carry explicit `ClockedBy` bounds on steps, number of queries, and query lengths;
  because every program obeys its syntactic clock on every oracle, these bounds are automatic
  (`inP_iff`, `inNP_iff`). No equivalence with Turing machines is claimed: the language has
  the closure constructs needed for the constructions of this development, and all theorems
  are statements about this model. Step counts follow a fixed cost model in which a primitive
  operation is charged its input length plus its output length plus one.
- **Universal step.** The `eval` constructor decodes a program from a unary code and runs it
  on the current oracle, within witness and clock budgets that are part of its input, at a
  cost charged to the caller. Its semantics is defined by stratified reflection depth
  (`evLevel`), and `evTop_eq` proves that it coincides with the genuine run. This instruction
  makes `univNPRel S ∈ NP^S` provable inside the model.
- **Subroutine failure.** In `handle r n` a reply of the handler `r` longer than one bit
  signals failure and voids the step. Deterministic oracle replacement uses handlers
  normalized by `bitP`, which never fail; failure is used only for the certified simulation
  of Section 10.
- **Level one of the extended hierarchy.** `EL_k ∩ NP = L_k` is proved for `k ≥ 2`. At
  `k = 1` only `L_1 ⊆ EL_1` (`lowRel_one_sub_EL1`) is provable without further assumptions,
  since `EL_1 ∩ NP` consists of the sets `A ∈ NP` with `NP^A ⊆ P^{NP}`.
-/

set_option autoImplicit false

namespace PNP.AH92

/-! ## Section 1: Words, Languages, Pairing, Tables, and Polynomial Bounds -/

/-- Binary words over `{false, true}`. -/
abbrev Word := List Bool

/-- An oracle is a total Boolean predicate on binary words. -/
abbrev Oracle := Word → Bool

/-- A decision language is a total Boolean predicate on binary words. -/
abbrev Lang := Word → Bool

/-- The constant-`false` empty oracle `∅`. -/
def emptyOracle : Oracle := fun _ => false

/-- Decodes the Boolean truth value of a word by reading its leading bit (`false` on `[]`). -/
def wordToBool : Word → Bool
  | true :: _ => true
  | _ => false

/-- `wordToBool` recovers the Boolean value of any singleton word `[b]`. -/
@[simp] theorem wordToBool_singleton (b : Bool) : wordToBool [b] = b := by
  cases b <;> rfl

/-- `wordToBool` returns `false` on the empty word. -/
@[simp] theorem wordToBool_nil : wordToBool [] = false := rfl

/-- Pointwise Boolean complement of a language. -/
def compLang (L : Lang) : Lang := fun x => !L x

/-- Complementing twice returns the original language. -/
@[simp] theorem compLang_compLang (L : Lang) : compLang (compLang L) = L := by
  funext x
  simp [compLang]

/-- Disjoint oracle join `A ⊕ B`: words `false :: w` are routed to `A`, words `true :: w` are
routed to `B`, and the empty word is rejected. -/
def join (A B : Oracle) : Oracle
  | [] => false
  | false :: w => A w
  | true :: w => B w

/-- The left half of `join A B` is `A`. -/
@[simp] theorem join_left (A B : Oracle) (w : Word) : join A B (false :: w) = A w := rfl

/-- The right half of `join A B` is `B`. -/
@[simp] theorem join_right (A B : Oracle) (w : Word) : join A B (true :: w) = B w := rfl

/-- `join A B` rejects the empty word. -/
@[simp] theorem join_nil (A B : Oracle) : join A B [] = false := rfl

/-- Unary encoding of a natural number `n` as `n` copies of `true`. -/
def unary (n : Nat) : Word := List.replicate n true

/-- Length of `unary n` is `n`. -/
@[simp] theorem unary_length (n : Nat) : (unary n).length = n := by
  simp [unary]

/-- Every unary word consists only of `true` bits. -/
@[simp] theorem unary_all (n : Nat) : (unary n).all id = true := by
  simp [unary]

/-- A word consisting only of `true` bits is the unary word of its own length. -/
theorem eq_unary_of_all {x : Word} (h : x.all id = true) : x = unary x.length := by
  induction x with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.all_cons, Bool.and_eq_true, id] at h
    rw [h.1, ih h.2]
    simp [unary, List.replicate_succ]

/-- 2-bit escaping for self-delimiting pairing: `b ↦ [b, false]`. -/
def escapeWord : Word → Word
  | [] => []
  | b :: bs => b :: false :: escapeWord bs

/-- `escapeWord` doubles the bit-length of its argument. -/
@[simp] theorem escapeWord_length (x : Word) : (escapeWord x).length = 2 * x.length := by
  induction x with
  | nil => rfl
  | cons b bs ih => simp [escapeWord, ih]; omega

/-- Self-delimiting pairing `pairWord x w := escapeWord x ++ [true, true] ++ w`. -/
def pairWord (x w : Word) : Word := escapeWord x ++ [true, true] ++ w

/-- Exact length of `pairWord x w`. -/
@[simp] theorem pairWord_length (x w : Word) :
    (pairWord x w).length = 2 * x.length + w.length + 2 := by
  simp [pairWord]
  omega

/-- Linear-scan inverse decoder for `pairWord`. -/
def unpairWord : Word → Option (Word × Word)
  | true :: true :: rest => some ([], rest)
  | b :: false :: rest =>
    match unpairWord rest with
    | some (xs, ys) => some (b :: xs, ys)
    | none => none
  | _ => none

/-- `unpairWord` is a left inverse to `pairWord`. -/
@[simp] theorem unpairWord_pairWord (x w : Word) : unpairWord (pairWord x w) = some (x, w) := by
  induction x with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [pairWord, escapeWord, unpairWord] at ih ⊢ <;> rw [ih]

/-- Soundness of `unpairWord`: any successfully decoded word equals `pairWord x w`. -/
theorem unpairWord_sound : ∀ {zs x w : Word}, unpairWord zs = some (x, w) → zs = pairWord x w
  | [], _, _, h => by simp [unpairWord] at h
  | [_], _, _, h => by simp [unpairWord] at h
  | true :: true :: rest, x, w, h => by
    simp only [unpairWord, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | false :: true :: _, _, _, h => by simp [unpairWord] at h
  | b :: false :: rest, x, w, h => by
    simp only [unpairWord] at h
    cases hu : unpairWord rest with
    | none => rw [hu] at h; simp at h
    | some p =>
      rcases p with ⟨xs, ys⟩
      rw [hu] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have ih := unpairWord_sound hu
      simp [pairWord, escapeWord, ih]

/-- First projection of `unpairWord`, defaulting to `[]` on malformed inputs. -/
def fstWord (w : Word) : Word :=
  match unpairWord w with
  | some (a, _) => a
  | none => []

/-- Second projection of `unpairWord`, defaulting to `[]` on malformed inputs. -/
def sndWord (w : Word) : Word :=
  match unpairWord w with
  | some (_, b) => b
  | none => []

/-- `fstWord (pairWord x w) = x`. -/
@[simp] theorem fstWord_pairWord (x w : Word) : fstWord (pairWord x w) = x := by
  simp [fstWord]

/-- `sndWord (pairWord x w) = w`. -/
@[simp] theorem sndWord_pairWord (x w : Word) : sndWord (pairWord x w) = w := by
  simp [sndWord]

/-- Length of `fstWord w` never exceeds `w.length`. -/
theorem fstWord_length_le (w : Word) : (fstWord w).length ≤ w.length := by
  unfold fstWord
  cases hu : unpairWord w with
  | none => simp
  | some p =>
    rcases p with ⟨a, b⟩
    have hl := congrArg List.length (unpairWord_sound hu)
    simp only [pairWord_length] at hl
    dsimp only
    omega

/-- Length of `sndWord w` never exceeds `w.length`. -/
theorem sndWord_length_le (w : Word) : (sndWord w).length ≤ w.length := by
  unfold sndWord
  cases hu : unpairWord w with
  | none => simp
  | some p =>
    rcases p with ⟨a, b⟩
    have hl := congrArg List.length (unpairWord_sound hu)
    simp only [pairWord_length] at hl
    dsimp only
    omega

/-- The two components of any word have total length at most the length of the word. -/
theorem fstWord_sndWord_length_le (w : Word) :
    (fstWord w).length + (sndWord w).length ≤ w.length := by
  unfold fstWord sndWord
  cases hu : unpairWord w with
  | none => simp
  | some p =>
    rcases p with ⟨a, b⟩
    have hl := congrArg List.length (unpairWord_sound hu)
    simp only [pairWord_length] at hl
    dsimp only
    omega

/-- Self-delimiting table encoding of a finite list of words: each entry is escaped and
terminated by the marker `[true, true]`. -/
def packTable : List Word → Word
  | [] => []
  | w :: ws => escapeWord w ++ true :: true :: packTable ws

/-- Linear scan deciding whether the query word `q` occurs among the entries of an encoded table;
`acc` holds the reversed bits of the entry currently being read. -/
def tableScan (q : Word) : Word → Word → Bool
  | acc, true :: true :: rest => decide (acc.reverse = q) || tableScan q [] rest
  | acc, b :: false :: rest => tableScan q (b :: acc) rest
  | _, _ => false

/-- Membership test of a query word `q` in an encoded table `τ`. -/
def tableMem (τ q : Word) : Bool := tableScan q [] τ

/-- Scanning one packed entry compares it with the query and continues with the rest. -/
theorem tableScan_entry (q w rest : Word) : ∀ acc : Word,
    tableScan q acc (escapeWord w ++ true :: true :: rest) =
      (decide (acc.reverse ++ w = q) || tableScan q [] rest) := by
  induction w with
  | nil => intro acc; simp [escapeWord, tableScan]
  | cons b bs ih =>
    intro acc
    simp only [escapeWord, List.cons_append, tableScan]
    rw [ih (b :: acc)]
    simp

/-- A packed table contains exactly the words of the list it encodes. -/
theorem tableMem_packTable (ws : List Word) (q : Word) :
    tableMem (packTable ws) q = decide (q ∈ ws) := by
  induction ws with
  | nil => simp [tableMem, packTable, tableScan]
  | cons w ws ih =>
    unfold tableMem at ih ⊢
    rw [packTable, tableScan_entry, ih]
    by_cases h : w = q
    · simp [h]
    · have h' : ¬ q = w := fun e => h e.symm
      simp [h, h']

/-- A packed table of `k` entries of length at most `m` occupies at most `k * (2 * m + 2)`
bits. -/
theorem packTable_length_le (m : Nat) : ∀ ws : List Word, (∀ w ∈ ws, w.length ≤ m) →
    (packTable ws).length ≤ ws.length * (2 * m + 2)
  | [], _ => by simp [packTable]
  | w :: ws, h => by
    have ih := packTable_length_le m ws (fun v hv => h v (List.mem_cons_of_mem _ hv))
    have hw := h w List.mem_cons_self
    simp only [packTable, List.length_append, escapeWord_length, List.length_cons]
    have hmul : (ws.length + 1) * (2 * m + 2) = ws.length * (2 * m + 2) + (2 * m + 2) :=
      Nat.succ_mul ws.length (2 * m + 2)
    omega

/-- Decodes a packed table into its list of entries; `acc` holds the reversed bits of the entry
currently being read, and a malformed tail is dropped. -/
def tableEntries : Word → Word → List Word
  | acc, true :: true :: rest => acc.reverse :: tableEntries [] rest
  | acc, b :: false :: rest => tableEntries (b :: acc) rest
  | _, _ => []

/-- Decoding one packed entry yields the entry followed by the decoding of the rest. -/
theorem tableEntries_entry (w rest : Word) : ∀ acc : Word,
    tableEntries acc (escapeWord w ++ true :: true :: rest) =
      (acc.reverse ++ w) :: tableEntries [] rest := by
  induction w with
  | nil => intro acc; simp [escapeWord, tableEntries]
  | cons b bs ih =>
    intro acc
    simp only [escapeWord, List.cons_append, tableEntries]
    rw [ih (b :: acc)]
    simp

/-- Decoding a packed table returns the list it encodes. -/
theorem tableEntries_packTable (ws : List Word) : tableEntries [] (packTable ws) = ws := by
  induction ws with
  | nil => simp [packTable, tableEntries]
  | cons w ws ih =>
    rw [packTable, tableEntries_entry, ih]
    simp

/-- Every entry of a packed table is no longer than the table. -/
theorem length_le_packTable_of_mem : ∀ {ws : List Word} {w : Word}, w ∈ ws →
    w.length ≤ (packTable ws).length
  | v :: ws, w, h => by
    simp only [packTable, List.length_append, escapeWord_length, List.length_cons]
    rcases List.mem_cons.mp h with rfl | h'
    · omega
    · have := length_le_packTable_of_mem h'
      omega

/-- Keyed lookup in a packed table of entries `pairWord key value`: the value of the first entry
whose key is `q` (the empty word if there is none), truncated to the length of the table. -/
def tableAssoc (τ q : Word) : Word :=
  (match (tableEntries [] τ).find? (fun e => decide (fstWord e = q)) with
    | some e => sndWord e
    | none => []).take τ.length

/-- A keyed lookup returns at most as many bits as the table has. -/
theorem tableAssoc_length_le (τ q : Word) : (tableAssoc τ q).length ≤ τ.length := by
  unfold tableAssoc
  rw [List.length_take]
  exact Nat.min_le_left _ _

/-- In a list of key–value entries built by a function of the key, the first entry with key `q`
is the entry of `q`. -/
theorem find_keyed_entry (f : Word → Word) {q : Word} : ∀ {ks : List Word}, q ∈ ks →
    (ks.map (fun k => pairWord k (f k))).find? (fun e => decide (fstWord e = q)) =
      some (pairWord q (f q))
  | k :: ks, h => by
    simp only [List.map_cons, List.find?_cons, fstWord_pairWord]
    by_cases hk : k = q
    · subst hk
      simp
    · have hq : q ∈ ks := by
        rcases List.mem_cons.mp h with h' | h'
        · exact absurd h'.symm hk
        · exact h'
      simp only [hk, decide_false]
      exact find_keyed_entry f hq

/-- Keyed lookup in a packed table of key–value entries built by a function of the key returns
the value of every listed key. -/
theorem tableAssoc_packTable_map (f : Word → Word) {ks : List Word} {q : Word} (hq : q ∈ ks) :
    tableAssoc (packTable (ks.map (fun k => pairWord k (f k)))) q = f q := by
  have hmem : pairWord q (f q) ∈ ks.map (fun k => pairWord k (f k)) :=
    List.mem_map.mpr ⟨q, hq, rfl⟩
  have hlen := length_le_packTable_of_mem hmem
  simp only [pairWord_length] at hlen
  unfold tableAssoc
  rw [tableEntries_packTable, find_keyed_entry f hq]
  simp only [sndWord_pairWord]
  exact List.take_of_length_le (by omega)

/-- Lookup in a tally table: `q` must be unary and bit number `|q|` of `τ` must be `true`. -/
def tallyGet (τ q : Word) : Bool := q.all id && τ.getD q.length false

/-- All binary words of length exactly `n`. -/
def allWords : Nat → List Word
  | 0 => [[]]
  | n + 1 => (allWords n).map (List.cons false) ++ (allWords n).map (List.cons true)

/-- `allWords n` contains exactly the words of length `n`. -/
theorem mem_allWords : ∀ {n : Nat} {w : Word}, w ∈ allWords n ↔ w.length = n
  | 0, w => by cases w <;> simp [allWords]
  | n + 1, [] => by simp [allWords]
  | n + 1, b :: w => by
    have ih := @mem_allWords n w
    cases b <;> simp [allWords, ih]

/-- There are exactly `2 ^ n` binary words of length `n`. -/
theorem allWords_length : ∀ n : Nat, (allWords n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    simp only [allWords, List.length_append, List.length_map, allWords_length n]
    rw [Nat.pow_succ]
    omega

/-- All binary words of length at most `n`. -/
def allWordsLe : Nat → List Word
  | 0 => [[]]
  | n + 1 => allWordsLe n ++ allWords (n + 1)

/-- `allWordsLe n` contains exactly the words of length at most `n`. -/
theorem mem_allWordsLe : ∀ {n : Nat} {w : Word}, w ∈ allWordsLe n ↔ w.length ≤ n
  | 0, w => by cases w <;> simp [allWordsLe]
  | n + 1, w => by
    simp only [allWordsLe, List.mem_append, mem_allWords, @mem_allWordsLe n w]
    omega

/-- Explicit monotone polynomial upper bound `n ↦ coeff * (n + 1) ^ deg`. -/
structure PolyBound where
  -- Leading multiplicative coefficient.
  coeff : Nat
  -- Polynomial degree.
  deg : Nat
  deriving DecidableEq, Encodable

/-- Evaluates a `PolyBound` at input length `n`. -/
def PolyBound.eval (p : PolyBound) (n : Nat) : Nat :=
  p.coeff * (n + 1) ^ p.deg

/-- Constant polynomial bound `c`. -/
def PolyBound.const (c : Nat) : PolyBound := ⟨c, 0⟩

/-- Linear polynomial bound `n ↦ n + 1`. -/
def PolyBound.lin : PolyBound := ⟨1, 1⟩

/-- Pointwise upper-bounding sum of two `PolyBound`s. -/
def PolyBound.add (p q : PolyBound) : PolyBound :=
  ⟨p.coeff + q.coeff, max p.deg q.deg⟩

/-- Exact product of two `PolyBound`s. -/
def PolyBound.mul (p q : PolyBound) : PolyBound :=
  ⟨p.coeff * q.coeff, p.deg + q.deg⟩

/-- Upper-bounding composition of two `PolyBound`s (`p.eval (q.eval n) ≤ (p.comp q).eval n`). -/
def PolyBound.comp (p q : PolyBound) : PolyBound :=
  ⟨p.coeff * (q.coeff + 1) ^ p.deg, q.deg * p.deg⟩

/-- Monotonicity of `PolyBound.eval` in the input length `n`. -/
theorem PolyBound.mono (p : PolyBound) {m n : Nat} (h : m ≤ n) :
    p.eval m ≤ p.eval n := by
  unfold PolyBound.eval
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h) p.deg)

/-- Evaluation of `PolyBound.const c`. -/
@[simp] theorem PolyBound.eval_const (c n : Nat) : (PolyBound.const c).eval n = c := by
  simp [PolyBound.const, PolyBound.eval]

/-- Evaluation of `PolyBound.lin`. -/
@[simp] theorem PolyBound.eval_lin (n : Nat) : PolyBound.lin.eval n = n + 1 := by
  simp [PolyBound.lin, PolyBound.eval]

/-- `PolyBound.add` upper-bounds the pointwise sum `p.eval n + q.eval n`. -/
theorem PolyBound.eval_add_le (p q : PolyBound) (n : Nat) :
    p.eval n + q.eval n ≤ (p.add q).eval n := by
  unfold PolyBound.add PolyBound.eval
  rw [Nat.add_mul]
  have hp : (n + 1) ^ p.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left _ _)
  have hq : (n + 1) ^ q.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right _ _)
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hp) (Nat.mul_le_mul_left _ hq)

/-- Exact evaluation of `PolyBound.mul`. -/
theorem PolyBound.eval_mul (p q : PolyBound) (n : Nat) :
    (p.mul q).eval n = p.eval n * q.eval n := by
  unfold PolyBound.mul PolyBound.eval
  rw [Nat.pow_add]
  ring

/-- `PolyBound.comp` upper-bounds `p.eval (q.eval n)`. -/
theorem PolyBound.eval_comp_le (p q : PolyBound) (n : Nat) :
    p.eval (q.eval n) ≤ (p.comp q).eval n := by
  unfold PolyBound.comp PolyBound.eval
  have h1 : q.coeff * (n + 1) ^ q.deg + 1 ≤ (q.coeff + 1) * (n + 1) ^ q.deg := by
    have hpos : 1 ≤ (n + 1) ^ q.deg := Nat.one_le_pow _ _ (Nat.succ_pos n)
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have h2 : (q.coeff * (n + 1) ^ q.deg + 1) ^ p.deg ≤
      ((q.coeff + 1) * (n + 1) ^ q.deg) ^ p.deg :=
    Nat.pow_le_pow_left h1 p.deg
  rw [Nat.mul_pow, ← Nat.pow_mul] at h2
  calc
    p.coeff * (q.coeff * (n + 1) ^ q.deg + 1) ^ p.deg
      ≤ p.coeff * ((q.coeff + 1) ^ p.deg * (n + 1) ^ (q.deg * p.deg)) :=
        Nat.mul_le_mul_left _ h2
    _ = p.coeff * (q.coeff + 1) ^ p.deg * (n + 1) ^ (q.deg * p.deg) := by ring

/-- Composition bound through any intermediate value `m ≤ q.eval n`. -/
theorem PolyBound.eval_le_comp (p q : PolyBound) {m n : Nat} (h : m ≤ q.eval n) :
    p.eval m ≤ (p.comp q).eval n :=
  Nat.le_trans (p.mono h) (p.eval_comp_le q n)

/-- The left summand is bounded by `PolyBound.add`. -/
theorem PolyBound.le_add_left (p q : PolyBound) (n : Nat) : p.eval n ≤ (p.add q).eval n :=
  Nat.le_trans (Nat.le_add_right _ _) (p.eval_add_le q n)

/-- The right summand is bounded by `PolyBound.add`. -/
theorem PolyBound.le_add_right (p q : PolyBound) (n : Nat) : q.eval n ≤ (p.add q).eval n :=
  Nat.le_trans (Nat.le_add_left _ _) (p.eval_add_le q n)

/-! ## Section 2: Concrete Clocked Oracle Programs (`OracleProg`, `runProg`) -/

/-- Primitive oracle-free word operations. Each primitive is an explicit linear-scan word
function whose output length is polynomially bounded (`PrimOp.bound`) and whose execution is
charged `|input| + |output| + 1` steps. -/
inductive PrimOp : Type
  -- Return the input unchanged.
  | ident
  -- Emit the fixed literal word `w`.
  | const (w : Word)
  -- First component of a `pairWord`.
  | fst
  -- Second component of a `pairWord`.
  | snd
  -- Concatenate the two components of a `pairWord`.
  | app
  -- On `pairWord c (pairWord a b)`: return `a` if `c` is true, else `b`.
  | sel
  -- Boolean negation of the truth value of the input.
  | not
  -- Boolean conjunction of the truth values of the two components of a `pairWord`.
  | and
  -- On `pairWord a b`: test `|a| ≤ |b|`.
  | lenLe
  -- On `pairWord a b`: test `|a| = |b|`.
  | lenEq
  -- Test whether every bit of the input is `true`.
  | isUnary
  -- Replace the input by the unary word of the same length.
  | ones
  -- Emit the unary word of length `T.eval |input|`.
  | pad (T : PolyBound)
  -- Drop the first bit of the input.
  | tail
  -- Prepend the bit `b` to the input.
  | cons (b : Bool)
  -- On `pairWord a b`: the first `|a|` bits of `b`.
  | takeLen
  -- On `pairWord a b`: the word `b` without its first `|a|` bits.
  | dropLen
  -- On `pairWord τ q`: test whether `q` occurs in the encoded table `τ`.
  | inTable
  -- On `pairWord τ q`: tally-table lookup `tallyGet τ q`.
  | tallyBit
  -- On `pairWord τ q`: keyed table lookup `tableAssoc τ q`.
  | assoc
  deriving Encodable

/-- Word function computed by a primitive operation. -/
def PrimOp.eval : PrimOp → Word → Word
  | .ident, x => x
  | .const w, _ => w
  | .fst, x => fstWord x
  | .snd, x => sndWord x
  | .app, x => fstWord x ++ sndWord x
  | .sel, x => if wordToBool (fstWord x) then fstWord (sndWord x) else sndWord (sndWord x)
  | .not, x => [!wordToBool x]
  | .and, x => [wordToBool (fstWord x) && wordToBool (sndWord x)]
  | .lenLe, x => [decide ((fstWord x).length ≤ (sndWord x).length)]
  | .lenEq, x => [decide ((fstWord x).length = (sndWord x).length)]
  | .isUnary, x => [x.all id]
  | .ones, x => unary x.length
  | .pad T, x => unary (T.eval x.length)
  | .tail, x => x.tail
  | .cons b, x => b :: x
  | .takeLen, x => (sndWord x).take (fstWord x).length
  | .dropLen, x => (sndWord x).drop (fstWord x).length
  | .inTable, x => [tableMem (fstWord x) (sndWord x)]
  | .tallyBit, x => [tallyGet (fstWord x) (sndWord x)]
  | .assoc, x => tableAssoc (fstWord x) (sndWord x)

/-- Polynomial bound on the output length of a primitive operation. -/
def PrimOp.bound : PrimOp → PolyBound
  | .const w => PolyBound.const w.length
  | .pad T => T
  | _ => PolyBound.lin

/-- The output of every primitive operation obeys its polynomial length bound. -/
theorem PrimOp.eval_length_le (f : PrimOp) (x : Word) :
    (f.eval x).length ≤ f.bound.eval x.length := by
  have h1 := fstWord_length_le x
  have h2 := sndWord_length_le x
  have h5 := fstWord_sndWord_length_le x
  have h6 := tableAssoc_length_le (fstWord x) (sndWord x)
  have h3 := fstWord_length_le (sndWord x)
  have h4 := sndWord_length_le (sndWord x)
  cases f <;> simp only [PrimOp.eval, PrimOp.bound, PolyBound.eval_lin, PolyBound.eval_const,
    List.length_append, List.length_cons, List.length_nil, List.length_tail, List.length_take,
    List.length_drop, unary_length] <;>
    first | omega | (split <;> omega)

/-- Countable syntactic language of clocked oracle word transducers. Every program is total,
and its running time on every oracle is bounded by the syntactic polynomial `clock`. -/
inductive OracleProg : Type
  -- Apply a primitive word operation.
  | prim (f : PrimOp)
  -- Ask the oracle about the input word and return the one-bit answer.
  | query
  -- Sequential composition: run `q`, then run `p` on its output.
  | comp (p q : OracleProg)
  -- Run `p` and `q` on the same input and pair their outputs.
  | pair (p q : OracleProg)
  -- Bounded loop: iterate `b` on `pairWord input acc` for `|input|` rounds, starting from the
  -- empty accumulator and clamping the accumulator to `|input| + 1` bits after every round.
  | fold (b : OracleProg)
  -- Oracle subroutine: on `pairWord c x`, run `n` on `x`, answering each of its oracle queries
  -- `q` by running `r` on `pairWord c q` against the real oracle. A reply of `r` longer than one
  -- bit signals failure; if any reply fails, the whole step outputs the empty word.
  | handle (r n : OracleProg)
  -- Clocked universal step: run an encoded program on the current oracle within explicit
  -- witness and clock budgets.
  | eval
  deriving Encodable

/-- Unary Gödel code of a program. -/
def codeOf (p : OracleProg) : Word := unary (Encodable.encode p)

/-- Decodes a program from the length of a code word (the identity program on junk). -/
def decodeProg (w : Word) : OracleProg :=
  (Encodable.decode (α := OracleProg) w.length).getD (.prim .ident)

/-- Decoding the code of a program returns the program. -/
@[simp] theorem decodeProg_codeOf (p : OracleProg) : decodeProg (codeOf p) = p := by
  simp [decodeProg, codeOf]

/-- Syntactic polynomial clock of a program: an a priori bound on its step count on inputs of
a given length, valid for every oracle (`runWith_steps_le_clock`). -/
def clock : OracleProg → PolyBound
  | .prim f => (PolyBound.lin.add f.bound).add (PolyBound.const 1)
  | .query => PolyBound.lin
  | .comp p q => ((clock q).add ((clock p).comp (clock q))).add (PolyBound.const 1)
  | .pair p q =>
    (((PolyBound.const 3).mul (clock p)).add ((PolyBound.const 2).mul (clock q))).add
      (PolyBound.const 3)
  | .fold b =>
    PolyBound.lin.add (PolyBound.lin.mul ((clock b).comp ((PolyBound.const 3).mul PolyBound.lin)))
  | .handle r n =>
    (PolyBound.lin.add (clock n)).add
      ((clock n).mul ((clock r).comp (((PolyBound.const 2).mul PolyBound.lin).add (clock n))))
  | .eval => (PolyBound.const 3).mul PolyBound.lin

/-- Result of running a program: output word, exact step count, and ordered oracle-query
trace. -/
structure ProgResult where
  -- Output word.
  val : Word
  -- Number of steps charged.
  steps : Nat
  -- Oracle queries in the order they were asked.
  queries : List Word

/-- Program decoded by the universal step from an input `pairWord inst w` with
`inst = pairWord code (pairWord x (pairWord wpad cpad))`: the program with code `code`. -/
def evalProg (z : Word) : OracleProg := decodeProg (fstWord (fstWord z))

/-- Input `pairWord x w` handed by the universal step to the decoded program. -/
def evalArg (z : Word) : Word := pairWord (fstWord (sndWord (fstWord z))) (sndWord z)

/-- Budget guard of the universal step: the witness `w` must fit the witness budget `|wpad|`,
and the syntactic clock of the decoded program on `pairWord x w` must fit the clock budget
`|cpad|`. -/
def evalGuard (z : Word) : Bool :=
  decide ((sndWord z).length ≤ (fstWord (sndWord (sndWord (fstWord z)))).length) &&
    decide ((clock (evalProg z)).eval (evalArg z).length ≤
      (sndWord (sndWord (sndWord (fstWord z)))).length)

/-- Decision bit of the universal step relative to an acceptance predicate `acc`: the budget
guard holds and the decoded program accepts its input according to `acc`. -/
def evalBit (acc : OracleProg → Word → Bool) (z : Word) : Bool :=
  evalGuard z && acc (evalProg z) (evalArg z)

/-- Bounded loop semantics: `k` rounds of the body `f` on `pairWord x acc`, with the accumulator
clamped to `|x| + 1` bits and steps and queries accumulated. -/
def foldRun (f : Word → ProgResult) (x : Word) : Nat → ProgResult
  | 0 => ⟨[], x.length + 1, []⟩
  | k + 1 =>
    ⟨((f (pairWord x (foldRun f x k).val)).val).take (x.length + 1),
      (foldRun f x k).steps + (f (pairWord x (foldRun f x k).val)).steps,
      (foldRun f x k).queries ++ (f (pairWord x (foldRun f x k).val)).queries⟩

/-- Operational semantics of `OracleProg` relative to an oracle `A` and an abstract evaluator
`ev` consulted by the universal step to run the decoded program on the current oracle. -/
def runWith (ev : OracleProg → Oracle → Word → ProgResult) :
    OracleProg → Oracle → Word → ProgResult
  | .prim f, _, x => ⟨f.eval x, x.length + (f.eval x).length + 1, []⟩
  | .query, A, x => ⟨[A x], x.length + 1, [x]⟩
  | .comp p q, A, x =>
    ⟨(runWith ev p A (runWith ev q A x).val).val,
      (runWith ev q A x).steps + (runWith ev p A (runWith ev q A x).val).steps + 1,
      (runWith ev q A x).queries ++ (runWith ev p A (runWith ev q A x).val).queries⟩
  | .pair p q, A, x =>
    ⟨pairWord (runWith ev p A x).val (runWith ev q A x).val,
      (runWith ev p A x).steps + (runWith ev q A x).steps +
        (pairWord (runWith ev p A x).val (runWith ev q A x).val).length + 1,
      (runWith ev p A x).queries ++ (runWith ev q A x).queries⟩
  | .fold b, A, x => foldRun (runWith ev b A) x x.length
  | .handle r n, A, z =>
    ⟨if (runWith ev n (fun q => wordToBool (runWith ev r A (pairWord (fstWord z) q)).val)
          (sndWord z)).queries.all
            (fun q => decide ((runWith ev r A (pairWord (fstWord z) q)).val.length ≤ 1)) = true
      then (runWith ev n (fun q => wordToBool (runWith ev r A (pairWord (fstWord z) q)).val)
        (sndWord z)).val
      else [],
      z.length + 1 +
        (runWith ev n (fun q => wordToBool (runWith ev r A (pairWord (fstWord z) q)).val)
          (sndWord z)).steps +
        ((runWith ev n (fun q => wordToBool (runWith ev r A (pairWord (fstWord z) q)).val)
          (sndWord z)).queries.map
            (fun q => (runWith ev r A (pairWord (fstWord z) q)).steps)).sum,
      (runWith ev n (fun q => wordToBool (runWith ev r A (pairWord (fstWord z) q)).val)
        (sndWord z)).queries.flatMap
          (fun q => (runWith ev r A (pairWord (fstWord z) q)).queries)⟩
  | .eval, A, z =>
    if evalGuard z = true then
      ⟨[wordToBool (ev (evalProg z) A (evalArg z)).val],
        2 * z.length + 1 + (ev (evalProg z) A (evalArg z)).steps,
        (ev (evalProg z) A (evalArg z)).queries⟩
    else ⟨[false], 2 * z.length + 1, []⟩

/-- Each summand of a mapped list is bounded by the total sum. -/
theorem le_sum_map_of_mem {α : Type} (f : α → Nat) :
    ∀ {l : List α} {a : α}, a ∈ l → f a ≤ (l.map f).sum
  | b :: l, a, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · simp
    · have := le_sum_map_of_mem f h'
      simp only [List.map_cons, List.sum_cons]
      omega

/-- Pointwise comparison of two mapped sums over the same list. -/
theorem sum_map_le_sum_map {α : Type} (f g : α → Nat) :
    ∀ l : List α, (∀ a ∈ l, f a ≤ g a) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => by simp
  | b :: l, h => by
    have h1 := h b List.mem_cons_self
    have h2 := sum_map_le_sum_map f g l (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [List.map_cons, List.sum_cons]
    omega

/-- A mapped sum with summands bounded by `B` is at most `length * B`. -/
theorem sum_map_le_length_mul {α : Type} (f : α → Nat) (B : Nat) :
    ∀ l : List α, (∀ a ∈ l, f a ≤ B) → (l.map f).sum ≤ l.length * B
  | [], _ => by simp
  | b :: l, h => by
    have h1 := h b List.mem_cons_self
    have h2 := sum_map_le_length_mul f B l (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- Resource sanity of a run result: the output length, the number of queries, and the length
of every query are bounded by the step count. -/
def ProgResult.Bounded (r : ProgResult) : Prop :=
  r.val.length ≤ r.steps ∧ r.queries.length ≤ r.steps ∧ ∀ q ∈ r.queries, q.length ≤ r.steps

/-- Admissible evaluators for the universal step: every evaluation is resource-sane, obeys the
syntactic clock of the evaluated program, and depends on the oracle only through its query
trace. -/
structure EvOK (ev : OracleProg → Oracle → Word → ProgResult) : Prop where
  -- Every evaluation is resource-sane.
  bounded : ∀ (q : OracleProg) (A : Oracle) (y : Word), (ev q A y).Bounded
  -- Every evaluation obeys the syntactic clock.
  steps : ∀ (q : OracleProg) (A : Oracle) (y : Word), (ev q A y).steps ≤ (clock q).eval y.length
  -- Evaluations depend on the oracle only through the query trace.
  congr : ∀ (q : OracleProg) (A B : Oracle) (y : Word),
    (∀ v ∈ (ev q A y).queries, A v = B v) → ev q B y = ev q A y

/-- Total length of the clock budget of a universal-step input is at most the input length. -/
theorem evalBudget_length_le (z : Word) :
    (sndWord (sndWord (sndWord (fstWord z)))).length ≤ z.length :=
  Nat.le_trans (sndWord_length_le _) (Nat.le_trans (sndWord_length_le _)
    (Nat.le_trans (sndWord_length_le _) (fstWord_length_le _)))

/-- Under the budget guard, the syntactic clock of the decoded program on its input is at most
the length of the universal-step input. -/
theorem evalGuard_clock_le {z : Word} (h : evalGuard z = true) :
    (clock (evalProg z)).eval (evalArg z).length ≤ z.length := by
  simp only [evalGuard, Bool.and_eq_true, decide_eq_true_eq] at h
  exact Nat.le_trans h.2 (evalBudget_length_le z)

/-- The bounded loop preserves resource sanity and keeps its accumulator clamped. -/
theorem foldRun_bounded {f : Word → ProgResult} (hf : ∀ y, (f y).Bounded) (x : Word) :
    ∀ k, (foldRun f x k).Bounded ∧ (foldRun f x k).val.length ≤ x.length + 1
  | 0 => by simp [foldRun, ProgResult.Bounded]
  | k + 1 => by
    obtain ⟨⟨h1, h2, h3⟩, _⟩ := foldRun_bounded hf x k
    obtain ⟨g1, g2, g3⟩ := hf (pairWord x (foldRun f x k).val)
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [foldRun, List.length_take]
      omega
    · simp only [foldRun, List.length_append]
      omega
    · intro q hq
      simp only [foldRun, List.mem_append] at hq ⊢
      rcases hq with hq | hq
      · exact Nat.le_trans (h3 q hq) (Nat.le_add_right _ _)
      · exact Nat.le_trans (g3 q hq) (Nat.le_add_left _ _)
    · simp only [foldRun, List.length_take]
      omega

/-- Every run is resource-sane: output length, query count, and query lengths are bounded by
the number of steps charged. -/
theorem runWith_bounded {ev : OracleProg → Oracle → Word → ProgResult} (hev : EvOK ev) :
    ∀ (p : OracleProg) (A : Oracle) (x : Word), (runWith ev p A x).Bounded
  | .prim f, A, x => by
    refine ⟨?_, ?_, ?_⟩ <;> simp [runWith]
    omega
  | .query, A, x => by
    refine ⟨?_, ?_, ?_⟩ <;> simp [runWith]
  | .comp p q, A, x => by
    obtain ⟨h1, h2, h3⟩ := runWith_bounded hev q A x
    obtain ⟨g1, g2, g3⟩ := runWith_bounded hev p A (runWith ev q A x).val
    refine ⟨?_, ?_, ?_⟩
    · simp only [runWith]
      omega
    · simp only [runWith, List.length_append]
      omega
    · intro y hy
      simp only [runWith, List.mem_append] at hy ⊢
      rcases hy with hy | hy
      · have := h3 y hy
        omega
      · have := g3 y hy
        omega
  | .pair p q, A, x => by
    obtain ⟨h1, h2, h3⟩ := runWith_bounded hev p A x
    obtain ⟨g1, g2, g3⟩ := runWith_bounded hev q A x
    refine ⟨?_, ?_, ?_⟩
    · simp only [runWith]
      omega
    · simp only [runWith, List.length_append]
      omega
    · intro y hy
      simp only [runWith, List.mem_append] at hy ⊢
      rcases hy with hy | hy
      · have := h3 y hy
        omega
      · have := g3 y hy
        omega
  | .fold b, A, x => by
    simp only [runWith]
    exact (foldRun_bounded (fun y => runWith_bounded hev b A y) x x.length).1
  | .handle r n, A, z => by
    obtain ⟨h1, h2, h3⟩ := runWith_bounded hev n
      (fun q => wordToBool (runWith ev r A (pairWord (fstWord z) q)).val) (sndWord z)
    have hr := fun q => runWith_bounded hev r A (pairWord (fstWord z) q)
    refine ⟨?_, ?_, ?_⟩
    · simp only [runWith]
      split
      · omega
      · simp
    · simp only [runWith, List.length_flatMap]
      have := sum_map_le_sum_map
        (fun q : Word => (runWith ev r A (pairWord (fstWord z) q)).queries.length)
        (fun q : Word => (runWith ev r A (pairWord (fstWord z) q)).steps)
        (runWith ev n (fun q => wordToBool (runWith ev r A (pairWord (fstWord z) q)).val)
          (sndWord z)).queries (fun q _ => (hr q).2.1)
      omega
    · intro y hy
      simp only [runWith, List.mem_flatMap] at hy ⊢
      obtain ⟨q0, hq0, hy⟩ := hy
      have h5 := (hr q0).2.2 y hy
      have h6 := le_sum_map_of_mem
        (fun q => (runWith ev r A (pairWord (fstWord z) q)).steps) hq0
      omega
  | .eval, A, z => by
    obtain ⟨_, h2, h3⟩ := hev.bounded (evalProg z) A (evalArg z)
    by_cases hg : evalGuard z = true
    · refine ⟨?_, ?_, ?_⟩
      · simp only [runWith, hg, ↓reduceIte, List.length_cons, List.length_nil]
        omega
      · simp only [runWith, hg, ↓reduceIte]
        omega
      · intro q hq
        simp only [runWith, hg, ↓reduceIte] at hq ⊢
        have := h3 q hq
        omega
    · refine ⟨?_, ?_, ?_⟩ <;> simp [runWith, hg]

/-- The bounded loop charges at most `|x| + 1 + k * B` steps when every round on a clamped
accumulator costs at most `B`. -/
theorem foldRun_steps_le {f : Word → ProgResult} (hb : ∀ y, (f y).Bounded) (x : Word) (B : Nat)
    (hf : ∀ y : Word, y.length ≤ 3 * x.length + 3 → (f y).steps ≤ B) :
    ∀ k, (foldRun f x k).steps ≤ x.length + 1 + k * B
  | 0 => by simp [foldRun]
  | k + 1 => by
    have ih := foldRun_steps_le hb x B hf k
    have hlen := (foldRun_bounded hb x k).2
    have hs := hf (pairWord x (foldRun f x k).val) (by simp only [pairWord_length]; omega)
    simp only [foldRun, Nat.succ_mul]
    omega

/-- **Clock theorem.** On every oracle and every input, the number of steps charged to a
program is bounded by its syntactic polynomial clock. -/
theorem runWith_steps_le_clock {ev : OracleProg → Oracle → Word → ProgResult} (hev : EvOK ev) :
    ∀ (p : OracleProg) (A : Oracle) (x : Word),
      (runWith ev p A x).steps ≤ (clock p).eval x.length
  | .prim f, A, x => by
    have h := f.eval_length_le x
    have h1 := PolyBound.eval_add_le PolyBound.lin f.bound x.length
    have h2 := PolyBound.eval_add_le (PolyBound.lin.add f.bound) (PolyBound.const 1) x.length
    simp only [PolyBound.eval_lin, PolyBound.eval_const] at h1 h2
    simp only [runWith, clock]
    omega
  | .query, A, x => by simp [runWith, clock]
  | .comp p q, A, x => by
    have hq := runWith_steps_le_clock hev q A x
    have hp := runWith_steps_le_clock hev p A (runWith ev q A x).val
    have hv := (runWith_bounded hev q A x).1
    have hc := (clock p).eval_le_comp (clock q) (Nat.le_trans hv hq)
    have h1 := PolyBound.eval_add_le (clock q) ((clock p).comp (clock q)) x.length
    have h2 := PolyBound.eval_add_le ((clock q).add ((clock p).comp (clock q)))
      (PolyBound.const 1) x.length
    simp only [PolyBound.eval_const] at h2
    simp only [runWith, clock]
    omega
  | .pair p q, A, x => by
    have hp := runWith_steps_le_clock hev p A x
    have hq := runWith_steps_le_clock hev q A x
    have hvp := (runWith_bounded hev p A x).1
    have hvq := (runWith_bounded hev q A x).1
    have h1 := PolyBound.eval_add_le ((PolyBound.const 3).mul (clock p))
      ((PolyBound.const 2).mul (clock q)) x.length
    have h2 := PolyBound.eval_add_le
      (((PolyBound.const 3).mul (clock p)).add ((PolyBound.const 2).mul (clock q)))
      (PolyBound.const 3) x.length
    simp only [PolyBound.eval_mul, PolyBound.eval_const] at h1 h2
    simp only [runWith, clock, pairWord_length]
    omega
  | .fold b, A, x => by
    have hB : ∀ y : Word, y.length ≤ 3 * x.length + 3 → (runWith ev b A y).steps ≤
        ((clock b).comp ((PolyBound.const 3).mul PolyBound.lin)).eval x.length := by
      intro y hy
      refine Nat.le_trans (runWith_steps_le_clock hev b A y) ((clock b).eval_le_comp _ ?_)
      simp only [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_lin]
      omega
    have h := foldRun_steps_le (fun y => runWith_bounded hev b A y) x _ hB x.length
    have h1 := PolyBound.eval_add_le PolyBound.lin
      (PolyBound.lin.mul ((clock b).comp ((PolyBound.const 3).mul PolyBound.lin))) x.length
    simp only [PolyBound.eval_mul, PolyBound.eval_lin, Nat.succ_mul] at h1
    simp only [runWith, clock]
    omega
  | .handle r n, A, z => by
    have hs := runWith_steps_le_clock hev n
      (fun q => wordToBool (runWith ev r A (pairWord (fstWord z) q)).val) (sndWord z)
    have hs' := (clock n).mono (sndWord_length_le z)
    obtain ⟨_, hq2, hq3⟩ := runWith_bounded hev n
      (fun q => wordToBool (runWith ev r A (pairWord (fstWord z) q)).val) (sndWord z)
    have hfst := fstWord_length_le z
    have hR : ∀ q ∈ (runWith ev n
        (fun q => wordToBool (runWith ev r A (pairWord (fstWord z) q)).val) (sndWord z)).queries,
        (runWith ev r A (pairWord (fstWord z) q)).steps ≤
          ((clock r).comp (((PolyBound.const 2).mul PolyBound.lin).add (clock n))).eval
            z.length := by
      intro q hq
      refine Nat.le_trans (runWith_steps_le_clock hev r A _) ((clock r).eval_le_comp _ ?_)
      have h1 := PolyBound.eval_add_le ((PolyBound.const 2).mul PolyBound.lin) (clock n) z.length
      simp only [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_lin] at h1
      have h2 := hq3 q hq
      simp only [pairWord_length]
      omega
    have hsum := sum_map_le_length_mul
      (fun q : Word => (runWith ev r A (pairWord (fstWord z) q)).steps) _ _ hR
    have hmul := Nat.mul_le_mul_right
      (((clock r).comp (((PolyBound.const 2).mul PolyBound.lin).add (clock n))).eval z.length)
      (Nat.le_trans hq2 (Nat.le_trans hs hs'))
    have h1 := PolyBound.eval_add_le PolyBound.lin (clock n) z.length
    have h2 := PolyBound.eval_add_le (PolyBound.lin.add (clock n))
      ((clock n).mul ((clock r).comp (((PolyBound.const 2).mul PolyBound.lin).add (clock n))))
      z.length
    simp only [PolyBound.eval_mul, PolyBound.eval_lin] at h1 h2
    simp only [runWith, clock]
    omega
  | .eval, A, z => by
    by_cases hg : evalGuard z = true
    · have hs := hev.steps (evalProg z) A (evalArg z)
      have hc := evalGuard_clock_le hg
      simp only [runWith, hg, ↓reduceIte, clock, PolyBound.eval_mul, PolyBound.eval_const,
        PolyBound.eval_lin]
      omega
    · simp only [runWith, hg, Bool.false_eq_true, ↓reduceIte, clock, PolyBound.eval_mul,
        PolyBound.eval_const, PolyBound.eval_lin]
      omega

/-- Loop congruence: two bodies that agree on every clamped loop state whose queries satisfy `P`
produce the same loop result, provided all queries of the first loop satisfy `P`. -/
theorem foldRun_congr {f g : Word → ProgResult} (P : Word → Prop) (hb : ∀ y, (f y).Bounded)
    (x : Word)
    (hfg : ∀ y : Word, y.length ≤ 3 * x.length + 3 → (∀ q ∈ (f y).queries, P q) → g y = f y) :
    ∀ k, (∀ q ∈ (foldRun f x k).queries, P q) → foldRun g x k = foldRun f x k
  | 0, _ => rfl
  | k + 1, h => by
    have hk : ∀ q ∈ (foldRun f x k).queries, P q := fun q hq =>
      h q (by simp only [foldRun, List.mem_append]; exact Or.inl hq)
    have ih := foldRun_congr P hb x hfg k hk
    have hlen := (foldRun_bounded hb x k).2
    have hy := hfg (pairWord x (foldRun f x k).val) (by simp only [pairWord_length]; omega)
      (fun q hq => h q (by simp only [foldRun, List.mem_append]; exact Or.inr hq))
    simp only [foldRun, ih, hy]

/-- **Query-trace congruence.** If two oracles agree on every query asked by a run, then the
run is identical (output, steps, and trace) on both oracles. -/
theorem runWith_oracle_congr {ev : OracleProg → Oracle → Word → ProgResult} (hev : EvOK ev) :
    ∀ (p : OracleProg) (A B : Oracle) (x : Word),
      (∀ q ∈ (runWith ev p A x).queries, A q = B q) → runWith ev p B x = runWith ev p A x
  | .prim f, A, B, x, _ => rfl
  | .query, A, B, x, h => by
    have := h x (by simp [runWith])
    simp [runWith, this]
  | .comp p q, A, B, x, h => by
    have hq := runWith_oracle_congr hev q A B x
      (fun y hy => h y (by simp only [runWith, List.mem_append]; exact Or.inl hy))
    have hp := runWith_oracle_congr hev p A B (runWith ev q A x).val
      (fun y hy => h y (by simp only [runWith, List.mem_append]; exact Or.inr hy))
    simp only [runWith, hq, hp]
  | .pair p q, A, B, x, h => by
    have hp := runWith_oracle_congr hev p A B x
      (fun y hy => h y (by simp only [runWith, List.mem_append]; exact Or.inl hy))
    have hq := runWith_oracle_congr hev q A B x
      (fun y hy => h y (by simp only [runWith, List.mem_append]; exact Or.inr hy))
    simp only [runWith, hp, hq]
  | .fold b, A, B, x, h => by
    simp only [runWith] at h ⊢
    exact foldRun_congr (fun q => A q = B q) (fun y => runWith_bounded hev b A y) x
      (fun y _ hy => runWith_oracle_congr hev b A B y hy) x.length h
  | .handle r n, A, B, z, h => by
    set OA : Oracle := fun q => wordToBool (runWith ev r A (pairWord (fstWord z) q)).val with hOA
    set OB : Oracle := fun q => wordToBool (runWith ev r B (pairWord (fstWord z) q)).val with hOB
    have hsub : ∀ q ∈ (runWith ev n OA (sndWord z)).queries,
        runWith ev r B (pairWord (fstWord z) q) = runWith ev r A (pairWord (fstWord z) q) := by
      intro q hq
      exact runWith_oracle_congr hev r A B _
        (fun y hy => h y (by simp only [runWith, List.mem_flatMap]; exact ⟨q, hq, hy⟩))
    have hn : runWith ev n OB (sndWord z) = runWith ev n OA (sndWord z) :=
      runWith_oracle_congr hev n OA OB (sndWord z) (fun q hq => by
        simp only [hOA, hOB]
        rw [hsub q hq])
    have hmap : (runWith ev n OA (sndWord z)).queries.map
          (fun q => (runWith ev r B (pairWord (fstWord z) q)).steps) =
        (runWith ev n OA (sndWord z)).queries.map
          (fun q => (runWith ev r A (pairWord (fstWord z) q)).steps) :=
      List.map_congr_left (fun q hq => by rw [hsub q hq])
    have hfm : (runWith ev n OA (sndWord z)).queries.flatMap
          (fun q => (runWith ev r B (pairWord (fstWord z) q)).queries) =
        (runWith ev n OA (sndWord z)).queries.flatMap
          (fun q => (runWith ev r A (pairWord (fstWord z) q)).queries) :=
      List.flatMap_congr (fun q hq => by rw [hsub q hq])
    have hval : (runWith ev n OA (sndWord z)).queries.all
          (fun q => decide ((runWith ev r B (pairWord (fstWord z) q)).val.length ≤ 1)) =
        (runWith ev n OA (sndWord z)).queries.all
          (fun q => decide ((runWith ev r A (pairWord (fstWord z) q)).val.length ≤ 1)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true]
      exact ⟨fun h' q hq => by rw [← hsub q hq]; exact h' q hq,
        fun h' q hq => by rw [hsub q hq]; exact h' q hq⟩
    simp only [runWith, ← hOA, ← hOB, hn, hmap, hfm, hval]
  | .eval, A, B, z, h => by
    by_cases hg : evalGuard z = true
    · have hq : ev (evalProg z) B (evalArg z) = ev (evalProg z) A (evalArg z) :=
        hev.congr _ A B _ (fun v hv => h v (by simp only [runWith, hg, ↓reduceIte]; exact hv))
      simp only [runWith, hg, ↓reduceIte, hq]
    · simp only [runWith, hg, Bool.false_eq_true, ↓reduceIte]

/-- **Evaluator congruence.** Two admissible evaluators that agree on all program–input pairs
whose syntactic clock is below `N` induce identical runs of every program whose own syntactic
clock on the given input is at most `N`. -/
theorem runWith_ev_congr {ev ev' : OracleProg → Oracle → Word → ProgResult} (hev : EvOK ev)
    (hev' : EvOK ev') (N : Nat)
    (hag : ∀ (q : OracleProg) (A : Oracle) (y : Word), (clock q).eval y.length < N →
      ev q A y = ev' q A y) :
    ∀ (p : OracleProg) (A : Oracle) (x : Word), (clock p).eval x.length ≤ N →
      runWith ev' p A x = runWith ev p A x
  | .prim f, A, x, _ => rfl
  | .query, A, x, _ => rfl
  | .comp p q, A, x, h => by
    have h1 := PolyBound.eval_add_le (clock q) ((clock p).comp (clock q)) x.length
    have h2 := PolyBound.le_add_left ((clock q).add ((clock p).comp (clock q)))
      (PolyBound.const 1) x.length
    simp only [clock] at h
    have hq := runWith_ev_congr hev hev' N hag q A x (by omega)
    have hv := (runWith_bounded hev q A x).1
    have hs := runWith_steps_le_clock hev q A x
    have hc := (clock p).eval_le_comp (clock q) (Nat.le_trans hv hs)
    have hp := runWith_ev_congr hev hev' N hag p A (runWith ev q A x).val (by omega)
    simp only [runWith, hq, hp]
  | .pair p q, A, x, h => by
    have h1 := PolyBound.eval_add_le ((PolyBound.const 3).mul (clock p))
      ((PolyBound.const 2).mul (clock q)) x.length
    have h2 := PolyBound.le_add_left
      (((PolyBound.const 3).mul (clock p)).add ((PolyBound.const 2).mul (clock q)))
      (PolyBound.const 3) x.length
    simp only [PolyBound.eval_mul, PolyBound.eval_const] at h1
    simp only [clock] at h
    have hp := runWith_ev_congr hev hev' N hag p A x (by omega)
    have hq := runWith_ev_congr hev hev' N hag q A x (by omega)
    simp only [runWith, hp, hq]
  | .fold b, A, x, h => by
    have hB : ∀ y : Word, y.length ≤ 3 * x.length + 3 → (clock b).eval y.length ≤ N := by
      intro y hy
      have h0 : y.length ≤ ((PolyBound.const 3).mul PolyBound.lin).eval x.length := by
        simp only [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_lin]
        omega
      have h1 := (clock b).eval_le_comp _ h0
      have h2 := PolyBound.le_add_right PolyBound.lin
        (PolyBound.lin.mul ((clock b).comp ((PolyBound.const 3).mul PolyBound.lin))) x.length
      simp only [PolyBound.eval_mul, PolyBound.eval_lin, Nat.succ_mul] at h2
      simp only [clock] at h
      omega
    simp only [runWith]
    exact foldRun_congr (fun _ => True) (fun y => runWith_bounded hev b A y) x
      (fun y hy _ => runWith_ev_congr hev hev' N hag b A y (hB y hy)) x.length (fun _ _ => trivial)
  | .handle r n, A, z, h => by
    have hfst := fstWord_length_le z
    have hsnd := (clock n).mono (sndWord_length_le z)
    have e1 := PolyBound.eval_add_le PolyBound.lin (clock n) z.length
    have e2 := PolyBound.eval_add_le (PolyBound.lin.add (clock n))
      ((clock n).mul ((clock r).comp (((PolyBound.const 2).mul PolyBound.lin).add (clock n))))
      z.length
    simp only [PolyBound.eval_mul, PolyBound.eval_lin] at e1 e2
    simp only [clock] at h
    set O : Oracle := fun q => wordToBool (runWith ev r A (pairWord (fstWord z) q)).val with hO
    set O' : Oracle := fun q => wordToBool (runWith ev' r A (pairWord (fstWord z) q)).val
      with hO'
    have hn := runWith_ev_congr hev hev' N hag n O (sndWord z) (by omega)
    obtain ⟨_, hq2, hq3⟩ := runWith_bounded hev n O (sndWord z)
    have hs := runWith_steps_le_clock hev n O (sndWord z)
    have hsub : ∀ q ∈ (runWith ev n O (sndWord z)).queries,
        runWith ev' r A (pairWord (fstWord z) q) = runWith ev r A (pairWord (fstWord z) q) := by
      intro q hq
      refine runWith_ev_congr hev hev' N hag r A _ ?_
      have hpos : 0 < (runWith ev n O (sndWord z)).queries.length := List.length_pos_of_mem hq
      have h3 := hq3 q hq
      have h4 := PolyBound.eval_add_le ((PolyBound.const 2).mul PolyBound.lin) (clock n) z.length
      simp only [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_lin] at h4
      have h5 : (pairWord (fstWord z) q).length ≤
          (((PolyBound.const 2).mul PolyBound.lin).add (clock n)).eval z.length := by
        simp only [pairWord_length]
        omega
      have h6 := (clock r).eval_le_comp _ h5
      have h7 := Nat.le_mul_of_pos_left
        (((clock r).comp (((PolyBound.const 2).mul PolyBound.lin).add (clock n))).eval z.length)
        (show 0 < (clock n).eval z.length by omega)
      omega
    have hn' : runWith ev' n O' (sndWord z) = runWith ev n O (sndWord z) := by
      rw [← hn]
      refine runWith_oracle_congr hev' n O O' (sndWord z) (fun q hq => ?_)
      rw [hn] at hq
      simp only [hO, hO']
      rw [hsub q hq]
    have hmap : (runWith ev n O (sndWord z)).queries.map
          (fun q => (runWith ev' r A (pairWord (fstWord z) q)).steps) =
        (runWith ev n O (sndWord z)).queries.map
          (fun q => (runWith ev r A (pairWord (fstWord z) q)).steps) :=
      List.map_congr_left (fun q hq => by rw [hsub q hq])
    have hfm : (runWith ev n O (sndWord z)).queries.flatMap
          (fun q => (runWith ev' r A (pairWord (fstWord z) q)).queries) =
        (runWith ev n O (sndWord z)).queries.flatMap
          (fun q => (runWith ev r A (pairWord (fstWord z) q)).queries) :=
      List.flatMap_congr (fun q hq => by rw [hsub q hq])
    have hval : (runWith ev n O (sndWord z)).queries.all
          (fun q => decide ((runWith ev' r A (pairWord (fstWord z) q)).val.length ≤ 1)) =
        (runWith ev n O (sndWord z)).queries.all
          (fun q => decide ((runWith ev r A (pairWord (fstWord z) q)).val.length ≤ 1)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true]
      exact ⟨fun h' q hq => by rw [← hsub q hq]; exact h' q hq,
        fun h' q hq => by rw [hsub q hq]; exact h' q hq⟩
    simp only [runWith, ← hO, ← hO', hn', hmap, hfm, hval]
  | .eval, A, z, h => by
    simp only [clock, PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_lin] at h
    by_cases hg : evalGuard z = true
    · have hc := evalGuard_clock_le hg
      simp only [runWith, hg, ↓reduceIte]
      rw [hag _ A _ (by omega)]
    · simp only [runWith, hg, Bool.false_eq_true, ↓reduceIte]

/-- Evaluator of the universal step at reflection depth `n`: depth `0` returns an empty result,
and depth `n + 1` runs the decoded program with depth-`n` evaluation of nested universal
steps. -/
def evLevel : Nat → OracleProg → Oracle → Word → ProgResult
  | 0, _, _, _ => ⟨[], 0, []⟩
  | n + 1, q, A, y => runWith (evLevel n) q A y

/-- Every reflection depth is an admissible evaluator. -/
theorem evLevel_ok : ∀ n : Nat, EvOK (evLevel n)
  | 0 => ⟨fun _ _ _ => by simp [evLevel, ProgResult.Bounded], fun _ _ _ => Nat.zero_le _,
      fun _ _ _ _ _ => rfl⟩
  | n + 1 => ⟨fun q A y => runWith_bounded (evLevel_ok n) q A y,
      fun q A y => runWith_steps_le_clock (evLevel_ok n) q A y,
      fun q A B y h => runWith_oracle_congr (evLevel_ok n) q A B y h⟩

/-- Reflection depth beyond the syntactic clock of a program–input pair is irrelevant. -/
theorem evLevel_succ : ∀ (n : Nat) (q : OracleProg) (A : Oracle) (y : Word),
    (clock q).eval y.length < n → evLevel (n + 1) q A y = evLevel n q A y
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, q, A, y, h => by
    show runWith (evLevel (n + 1)) q A y = runWith (evLevel n) q A y
    exact runWith_ev_congr (evLevel_ok n) (evLevel_ok (n + 1)) n
      (fun q' A' y' h' => (evLevel_succ n q' A' y' h').symm) q A y (by omega)

/-- All reflection depths above the syntactic clock of a program–input pair agree. -/
theorem evLevel_stable {n m : Nat} {q : OracleProg} {A : Oracle} {y : Word}
    (hn : (clock q).eval y.length < n) (hm : n ≤ m) : evLevel m q A y = evLevel n q A y := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [evLevel_succ m q A y (by omega), ih]

/-- Evaluator of the universal step: evaluation at a reflection depth just above the syntactic
clock of the evaluated program on the evaluated input. -/
def evTop (q : OracleProg) (A : Oracle) (y : Word) : ProgResult :=
  evLevel ((clock q).eval y.length + 1) q A y

/-- The top-level evaluator is admissible. -/
theorem evTop_ok : EvOK evTop :=
  ⟨fun q A y => (evLevel_ok _).bounded q A y, fun q A y => (evLevel_ok _).steps q A y,
    fun q A B y h => (evLevel_ok _).congr q A B y h⟩

/-- **Operational semantics of oracle programs.** `runProg p A x` runs program `p` on input `x`
with oracle `A`, returning the output word, the exact step count, and the query trace. -/
def runProg (p : OracleProg) (A : Oracle) (x : Word) : ProgResult := runWith evTop p A x

/-- Acceptance bit of a program: the truth value of its output word. -/
def accepts (p : OracleProg) (A : Oracle) (x : Word) : Bool := wordToBool (runProg p A x).val

/-- **Reflection fixed point.** The evaluator consulted by the universal step coincides with the
genuine run of the evaluated program on the current oracle. -/
theorem evTop_eq (q : OracleProg) (A : Oracle) (y : Word) : evTop q A y = runProg q A y := by
  show runWith (evLevel ((clock q).eval y.length)) q A y = runWith evTop q A y
  exact (runWith_ev_congr (evLevel_ok _) evTop_ok ((clock q).eval y.length)
    (fun q' A' y' h' => evLevel_stable (Nat.lt_succ_self _) h') q A y (Nat.le_refl _)).symm

/-- Every run of `runProg` is resource-sane. -/
theorem runProg_bounded (p : OracleProg) (A : Oracle) (x : Word) : (runProg p A x).Bounded :=
  runWith_bounded evTop_ok p A x

/-- Steps of `runProg` are bounded by the syntactic clock, uniformly in the oracle. -/
theorem runProg_steps_le_clock (p : OracleProg) (A : Oracle) (x : Word) :
    (runProg p A x).steps ≤ (clock p).eval x.length :=
  runWith_steps_le_clock evTop_ok p A x

/-- Query-trace congruence for `runProg`. -/
theorem runProg_oracle_congr (p : OracleProg) (A B : Oracle) (x : Word)
    (h : ∀ q ∈ (runProg p A x).queries, A q = B q) : runProg p B x = runProg p A x :=
  runWith_oracle_congr evTop_ok p A B x h

/-- Output of a primitive operation. -/
@[simp] theorem runProg_prim_val (f : PrimOp) (A : Oracle) (x : Word) :
    (runProg (.prim f) A x).val = f.eval x := rfl

/-- Output of an oracle query. -/
@[simp] theorem runProg_query_val (A : Oracle) (x : Word) :
    (runProg .query A x).val = [A x] := rfl

/-- Query trace of an oracle query. -/
@[simp] theorem runProg_query_queries (A : Oracle) (x : Word) :
    (runProg .query A x).queries = [x] := rfl

/-- Output of a sequential composition. -/
@[simp] theorem runProg_comp_val (p q : OracleProg) (A : Oracle) (x : Word) :
    (runProg (.comp p q) A x).val = (runProg p A (runProg q A x).val).val := rfl

/-- Output of a pairing. -/
@[simp] theorem runProg_pair_val (p q : OracleProg) (A : Oracle) (x : Word) :
    (runProg (.pair p q) A x).val = pairWord (runProg p A x).val (runProg q A x).val := rfl

/-- Output of a bounded loop. -/
theorem runProg_fold_val (b : OracleProg) (A : Oracle) (x : Word) :
    (runProg (.fold b) A x).val = (foldRun (runProg b A) x x.length).val := rfl

/-- Output of an oracle subroutine call: the inner program runs against the oracle computed
by the handler program, and the step outputs the empty word unless every handler reply along
the query trace is at most one bit long. -/
theorem runProg_handle_val (r n : OracleProg) (A : Oracle) (z : Word) :
    (runProg (.handle r n) A z).val =
      if (runProg n (fun q => accepts r A (pairWord (fstWord z) q)) (sndWord z)).queries.all
          (fun q => decide ((runProg r A (pairWord (fstWord z) q)).val.length ≤ 1)) = true
      then (runProg n (fun q => accepts r A (pairWord (fstWord z) q)) (sndWord z)).val
      else [] := rfl

/-- Output of the universal step: under the budget guard it is the decision of the decoded
program on the current oracle. -/
theorem runProg_eval_val (A : Oracle) (z : Word) :
    (runProg .eval A z).val = [evalBit (fun q y => accepts q A y) z] := by
  unfold evalBit accepts
  show (runWith evTop .eval A z).val = _
  by_cases hg : evalGuard z = true
  · simp only [runWith, hg, ↓reduceIte, evTop_eq, Bool.true_and]
  · have hg' : evalGuard z = false := by simpa using hg
    simp only [runWith, hg', Bool.false_eq_true, ↓reduceIte, Bool.false_and]

/-- Query trace of the universal step: under the budget guard it is the query trace of the
decoded program on the current oracle, and it is empty otherwise. -/
theorem runProg_eval_queries (A : Oracle) (z : Word) :
    (runProg .eval A z).queries =
      if evalGuard z = true then (runProg (evalProg z) A (evalArg z)).queries else [] := by
  show (runWith evTop .eval A z).queries = _
  by_cases hg : evalGuard z = true
  · simp only [runWith, hg, ↓reduceIte, evTop_eq]
  · simp only [runWith, hg, Bool.false_eq_true, ↓reduceIte]

attribute [simp] PrimOp.eval

/-! ## Section 3: Program Combinators -/

/-- First-component projection program. -/
abbrev fstP : OracleProg := .prim .fst

/-- Second-component projection program. -/
abbrev sndP : OracleProg := .prim .snd

/-- Identity program. -/
abbrev idP : OracleProg := .prim .ident

/-- Constant program emitting the literal word `w`. -/
abbrev constP (w : Word) : OracleProg := .prim (.const w)

/-- Acceptance of a sequential composition. -/
@[simp] theorem accepts_comp (p q : OracleProg) (A : Oracle) (x : Word) :
    accepts (.comp p q) A x = accepts p A (runProg q A x).val := rfl

/-- Acceptance of a bare oracle query is the oracle answer. -/
@[simp] theorem accepts_query (A : Oracle) (x : Word) : accepts .query A x = A x := by
  simp [accepts]

/-- Boolean conjunction of two decision programs. -/
def andP (p q : OracleProg) : OracleProg := .comp (.prim .and) (.pair p q)

/-- Acceptance of `andP`. -/
@[simp] theorem accepts_andP (p q : OracleProg) (A : Oracle) (x : Word) :
    accepts (andP p q) A x = (accepts p A x && accepts q A x) := by
  simp [accepts, andP]

/-- Boolean negation of a decision program. -/
def notP (p : OracleProg) : OracleProg := .comp (.prim .not) p

/-- Acceptance of `notP`. -/
@[simp] theorem accepts_notP (p : OracleProg) (A : Oracle) (x : Word) :
    accepts (notP p) A x = !accepts p A x := by
  simp [accepts, notP]

/-- Normalization of a decision program to a one-bit output. -/
def bitP (p : OracleProg) : OracleProg := notP (notP p)

/-- The output of a normalized decision program is exactly its decision bit. -/
@[simp] theorem runProg_bitP_val (p : OracleProg) (A : Oracle) (x : Word) :
    (runProg (bitP p) A x).val = [accepts p A x] := by
  simp [bitP, notP, accepts]

/-- Acceptance of a normalized decision program. -/
@[simp] theorem accepts_bitP (p : OracleProg) (A : Oracle) (x : Word) :
    accepts (bitP p) A x = accepts p A x := by
  simp [bitP]

/-- Output of an oracle subroutine call with a normalized handler: the handler never fails, so
the inner program simply runs against the oracle decided by the handler. -/
@[simp] theorem runProg_handle_bitP_val (r n : OracleProg) (A : Oracle) (z : Word) :
    (runProg (.handle (bitP r) n) A z).val =
      (runProg n (fun q => accepts r A (pairWord (fstWord z) q)) (sndWord z)).val := by
  rw [runProg_handle_val]
  simp

/-- Acceptance of an oracle subroutine call with a normalized handler. -/
@[simp] theorem accepts_handle_bitP (r n : OracleProg) (A : Oracle) (z : Word) :
    accepts (.handle (bitP r) n) A z =
      accepts n (fun q => accepts r A (pairWord (fstWord z) q)) (sndWord z) := by
  simp [accepts]

/-- Boolean disjunction of two decision programs. -/
def orP (p q : OracleProg) : OracleProg := notP (andP (notP p) (notP q))

/-- Acceptance of `orP`. -/
@[simp] theorem accepts_orP (p q : OracleProg) (A : Oracle) (x : Word) :
    accepts (orP p q) A x = (accepts p A x || accepts q A x) := by
  simp [orP]

/-- Conditional selection between the decisions of `p` and `q` according to the decision of
`c`. -/
def selP (c p q : OracleProg) : OracleProg := .comp (.prim .sel) (.pair c (.pair p q))

/-- Output of `selP`: the output of `p` if `c` accepts, and the output of `q` otherwise. -/
theorem runProg_selP_val (c p q : OracleProg) (A : Oracle) (x : Word) :
    (runProg (selP c p q) A x).val =
      if accepts c A x = true then (runProg p A x).val else (runProg q A x).val := by
  simp only [selP, accepts, runProg_comp_val, runProg_pair_val, runProg_prim_val, PrimOp.eval,
    fstWord_pairWord, sndWord_pairWord]
  rfl

/-- Acceptance of `selP`. -/
@[simp] theorem accepts_selP (c p q : OracleProg) (A : Oracle) (x : Word) :
    accepts (selP c p q) A x = if accepts c A x = true then accepts p A x else accepts q A x := by
  unfold accepts selP
  simp only [runProg_comp_val, runProg_pair_val, runProg_prim_val, PrimOp.eval,
    fstWord_pairWord, sndWord_pairWord]
  split <;> rfl

/-- Length comparison `|p x| ≤ |q x|` of the outputs of two programs. -/
def lenLeP (p q : OracleProg) : OracleProg := .comp (.prim .lenLe) (.pair p q)

/-- Acceptance of `lenLeP`. -/
@[simp] theorem accepts_lenLeP (p q : OracleProg) (A : Oracle) (x : Word) :
    accepts (lenLeP p q) A x =
      decide ((runProg p A x).val.length ≤ (runProg q A x).val.length) := by
  simp [accepts, lenLeP]

/-- Length equality test `|p x| = |q x|` of the outputs of two programs. -/
def lenEqP (p q : OracleProg) : OracleProg := .comp (.prim .lenEq) (.pair p q)

/-- Acceptance of `lenEqP`. -/
@[simp] theorem accepts_lenEqP (p q : OracleProg) (A : Oracle) (x : Word) :
    accepts (lenEqP p q) A x =
      decide ((runProg p A x).val.length = (runProg q A x).val.length) := by
  simp [accepts, lenEqP]

/-- Witness-length guard: on `pairWord x w`, accept iff `|w| ≤ q.eval |x|` and `p` accepts. -/
def guardP (q : PolyBound) (p : OracleProg) : OracleProg :=
  andP (lenLeP sndP (.comp (.prim (.pad q)) fstP)) p

/-- Acceptance of `guardP` on a pair. -/
@[simp] theorem accepts_guardP (q : PolyBound) (p : OracleProg) (A : Oracle) (x w : Word) :
    accepts (guardP q p) A (pairWord x w) =
      (decide (w.length ≤ q.eval x.length) && accepts p A (pairWord x w)) := by
  simp [guardP]

/-- Oracle replacement: run `n`, answering each oracle query `q` by the decision of `r` on `q`
against the real oracle. -/
def withOracle (r n : OracleProg) : OracleProg :=
  .comp (.handle (bitP (.comp r sndP)) n) (.pair (constP []) idP)

/-- Output of `withOracle r n` on oracle `A`: the output of `n` on the oracle decided by `r`
relative to `A`. -/
@[simp] theorem runProg_withOracle_val (r n : OracleProg) (A : Oracle) (x : Word) :
    (runProg (withOracle r n) A x).val = (runProg n (fun q => accepts r A q) x).val := by
  simp [withOracle]

/-- Acceptance of `withOracle`. -/
@[simp] theorem accepts_withOracle (r n : OracleProg) (A : Oracle) (x : Word) :
    accepts (withOracle r n) A x = accepts n (fun q => accepts r A q) x := by
  simp [accepts]

/-- Context-parameterized oracle replacement for verifiers: on `pairWord (pairWord c y) w`, run
`n` on `pairWord y w`, answering each oracle query `q` by the decision of `r` on
`pairWord c q`. -/
def ctxVerifier (r n : OracleProg) : OracleProg :=
  .comp (.handle (bitP r) n) (.pair (.comp fstP fstP) (.pair (.comp sndP fstP) sndP))

/-- Acceptance of `ctxVerifier`. -/
@[simp] theorem accepts_ctxVerifier (r n : OracleProg) (A : Oracle) (c y w : Word) :
    accepts (ctxVerifier r n) A (pairWord (pairWord c y) w) =
      accepts n (fun q => accepts r A (pairWord c q)) (pairWord y w) := by
  simp [accepts, ctxVerifier]

/-- `wordToBool` reads the leading bit of a nonempty word. -/
@[simp] theorem wordToBool_cons (b : Bool) (w : Word) : wordToBool (b :: w) = b := by
  cases b <;> rfl

/-- Acceptance of a primitive operation is the truth value of its output. -/
@[simp] theorem accepts_prim (f : PrimOp) (A : Oracle) (x : Word) :
    accepts (.prim f) A x = wordToBool (f.eval x) := rfl

/-! ## Section 4: Relativized Polynomial-Time Classes on Clocked Oracle Programs -/

/-- `p` is clocked by the polynomial `T` uniformly in the oracle: on every oracle and input, the
step count, the number of oracle queries, and the length of every oracle query are bounded by
`T.eval |x|`. -/
def ClockedBy (p : OracleProg) (T : PolyBound) : Prop :=
  ∀ (A : Oracle) (x : Word), (runProg p A x).steps ≤ T.eval x.length ∧
    (runProg p A x).queries.length ≤ T.eval x.length ∧
    ∀ q ∈ (runProg p A x).queries, q.length ≤ T.eval x.length

/-- Every program is clocked by its syntactic polynomial clock. -/
theorem clockedBy_clock (p : OracleProg) : ClockedBy p (clock p) := by
  intro A x
  obtain ⟨_, h2, h3⟩ := runProg_bounded p A x
  have hs := runProg_steps_le_clock p A x
  exact ⟨hs, Nat.le_trans h2 hs, fun q hq => Nat.le_trans (h3 q hq) hs⟩

/-- Relativized deterministic polynomial time `P^A`: `L` is decided by a polynomially clocked
oracle program with oracle `A`. -/
def InP (A : Oracle) (L : Lang) : Prop :=
  ∃ (p : OracleProg) (T : PolyBound), ClockedBy p T ∧ ∀ x, L x = accepts p A x

/-- `P^A` membership reduces to exhibiting a deciding program (its clock is automatic). -/
theorem inP_iff {A : Oracle} {L : Lang} :
    InP A L ↔ ∃ p : OracleProg, ∀ x, L x = accepts p A x :=
  ⟨fun ⟨p, _, _, h⟩ => ⟨p, h⟩, fun ⟨p, h⟩ => ⟨p, clock p, clockedBy_clock p, h⟩⟩

/-- Relativized nondeterministic polynomial time `NP^A`: `x ∈ L` iff some witness of polynomial
length is accepted by a polynomially clocked oracle verifier with oracle `A`. -/
def InNP (A : Oracle) (L : Lang) : Prop :=
  ∃ (p : OracleProg) (T q : PolyBound), ClockedBy p T ∧
    ∀ x, L x = true ↔ ∃ w : Word, w.length ≤ q.eval x.length ∧ accepts p A (pairWord x w) = true

/-- `NP^A` membership reduces to exhibiting a verifier and a witness-length bound. -/
theorem inNP_iff {A : Oracle} {L : Lang} :
    InNP A L ↔ ∃ (p : OracleProg) (q : PolyBound), ∀ x, L x = true ↔
      ∃ w : Word, w.length ≤ q.eval x.length ∧ accepts p A (pairWord x w) = true :=
  ⟨fun ⟨p, _, q, _, h⟩ => ⟨p, q, h⟩, fun ⟨p, q, h⟩ => ⟨p, clock p, q, clockedBy_clock p, h⟩⟩

/-- Relativized `co-NP^A`: the complement lies in `NP^A`. -/
def InCoNP (A : Oracle) (L : Lang) : Prop := InNP A (compLang L)

/-- Relativized polynomial hierarchy `Σ_k^{P,A}` as an oracle tower: `Σ_0^{P,A} = P^A` and
`Σ_{k+1}^{P,A} = NP^{Σ_k^{P,A}}`. -/
def InSigmaP : Nat → Oracle → Lang → Prop
  | 0, A, L => InP A L
  | k + 1, A, L => ∃ B : Lang, InSigmaP k A B ∧ InNP B L

/-- Relativized `Π_k^{P,A}`: the complement lies in `Σ_k^{P,A}`. -/
def InPiP (k : Nat) (A : Oracle) (L : Lang) : Prop := InSigmaP k A (compLang L)

/-- Relativized polynomial hierarchy `PH^A = ⋃_k Σ_k^{P,A}`. -/
def InPH (A : Oracle) (L : Lang) : Prop := ∃ k, InSigmaP k A L

/-- Number of random strings `r ∈ {0,1}^m` on which the probabilistic verifier `p` accepts
`pairWord x r` with oracle `A`. -/
def acceptCount (p : OracleProg) (A : Oracle) (x : Word) (m : Nat) : Nat :=
  (allWords m).countP (fun r => accepts p A (pairWord x r))

/-- Relativized one-sided-error probabilistic polynomial time `RP^A`: members are accepted on at
least half of the random strings of polynomial length, non-members on none. -/
def InRP (A : Oracle) (L : Lang) : Prop :=
  ∃ (p : OracleProg) (T q : PolyBound), ClockedBy p T ∧ ∀ x,
    (L x = true → 2 ^ q.eval x.length ≤ 2 * acceptCount p A x (q.eval x.length)) ∧
    (L x = false → acceptCount p A x (q.eval x.length) = 0)

/-- Relativized two-sided-error probabilistic polynomial time `BPP^A`: members are accepted on
at least `2/3` of the random strings of polynomial length, non-members on at most `1/3`. -/
def InBPP (A : Oracle) (L : Lang) : Prop :=
  ∃ (p : OracleProg) (T q : PolyBound), ClockedBy p T ∧ ∀ x,
    (L x = true → 2 * 2 ^ q.eval x.length ≤ 3 * acceptCount p A x (q.eval x.length)) ∧
    (L x = false → 3 * acceptCount p A x (q.eval x.length) ≤ 2 ^ q.eval x.length)

/-- Polynomial-time many-one reducibility `L ≤_m^p K`: a single clocked program computes, on
every oracle, the same reduction function from `L` to `K`. -/
def PolyManyOneRed (L K : Lang) : Prop :=
  ∃ f : OracleProg, ∀ (O : Oracle) (x : Word), L x = K (runProg f O x).val

/-- The language accepted by the verifier `p` with witness bound `q` relative to oracle `A`. -/
def npLang (A : Oracle) (p : OracleProg) (q : PolyBound) : Lang :=
  fun x => (allWordsLe (q.eval x.length)).any (fun w => accepts p A (pairWord x w))

/-- Membership in `npLang` is existence of a short accepted witness. -/
theorem npLang_iff (A : Oracle) (p : OracleProg) (q : PolyBound) (x : Word) :
    npLang A p q x = true ↔
      ∃ w : Word, w.length ≤ q.eval x.length ∧ accepts p A (pairWord x w) = true := by
  simp only [npLang, List.any_eq_true, mem_allWordsLe]

/-- The language of any verifier lies in `NP` relative to its oracle. -/
theorem inNP_npLang (A : Oracle) (p : OracleProg) (q : PolyBound) : InNP A (npLang A p q) :=
  inNP_iff.mpr ⟨p, q, npLang_iff A p q⟩

/-- **Strict verifier normal form.** Every `NP^A` language has a verifier that rejects, on every
oracle, all witnesses longer than its polynomial witness bound. -/
theorem inNP_iff_strict {A : Oracle} {L : Lang} :
    InNP A L ↔ ∃ (p : OracleProg) (q : PolyBound),
      (∀ (B : Oracle) (x w : Word), accepts p B (pairWord x w) = true →
        w.length ≤ q.eval x.length) ∧
      ∀ x, L x = true ↔ ∃ w : Word, accepts p A (pairWord x w) = true := by
  constructor
  · rintro ⟨p, _, q, _, h⟩
    refine ⟨guardP q p, q, ?_, ?_⟩
    · intro B x w hw
      simp only [accepts_guardP, Bool.and_eq_true, decide_eq_true_eq] at hw
      exact hw.1
    · intro x
      rw [h x]
      simp only [accepts_guardP, Bool.and_eq_true, decide_eq_true_eq]
  · rintro ⟨p, q, hs, h⟩
    refine inNP_iff.mpr ⟨p, q, fun x => ?_⟩
    rw [h x]
    exact ⟨fun ⟨w, hw⟩ => ⟨w, hs A x w hw, hw⟩, fun ⟨w, _, hw⟩ => ⟨w, hw⟩⟩

/-- Every oracle is decidable in polynomial time relative to itself. -/
theorem inP_self (A : Oracle) : InP A A :=
  inP_iff.mpr ⟨.query, fun x => by simp⟩

/-- `P^A` is closed under complement. -/
theorem inP_compl {A : Oracle} {L : Lang} (h : InP A L) : InP A (compLang L) := by
  obtain ⟨p, hp⟩ := inP_iff.mp h
  exact inP_iff.mpr ⟨notP p, fun x => by simp [compLang, hp x]⟩

/-- Transitivity of polynomial-time Turing reducibility: `B ∈ P^C` and `L ∈ P^B` give
`L ∈ P^C`. -/
theorem inP_trans {C B L : Lang} (hB : InP C B) (hL : InP B L) : InP C L := by
  obtain ⟨r, hr⟩ := inP_iff.mp hB
  obtain ⟨n, hn⟩ := inP_iff.mp hL
  refine inP_iff.mpr ⟨withOracle r n, fun x => ?_⟩
  have hO : (fun q => accepts r C q) = B := by
    funext q
    exact (hr q).symm
  rw [accepts_withOracle, hO]
  exact hn x

/-- Oracle replacement for verifiers: `B ∈ P^C` and `L ∈ NP^B` give `L ∈ NP^C`. -/
theorem inNP_of_inP_oracle {C B L : Lang} (hB : InP C B) (hL : InNP B L) : InNP C L := by
  obtain ⟨r, hr⟩ := inP_iff.mp hB
  obtain ⟨n, q, hn⟩ := inNP_iff.mp hL
  refine inNP_iff.mpr ⟨withOracle r n, q, fun x => ?_⟩
  have hO : (fun q => accepts r C q) = B := by
    funext q
    exact (hr q).symm
  simp only [accepts_withOracle, hO]
  exact hn x

/-- `P^A ⊆ NP^A`. -/
theorem inP_sub_inNP {A : Oracle} {L : Lang} (h : InP A L) : InNP A L := by
  obtain ⟨p, hp⟩ := inP_iff.mp h
  refine inNP_iff.mpr ⟨.comp p fstP, PolyBound.const 0, fun x => ?_⟩
  simp only [accepts_comp, runProg_prim_val, PrimOp.eval, fstWord_pairWord, ← hp x]
  exact ⟨fun h => ⟨[], by simp, h⟩, fun ⟨_, _, h⟩ => h⟩

/-- The left component of a join is polynomial-time decidable relative to the join. -/
theorem inP_join_left (A B : Oracle) : InP (join A B) A :=
  inP_iff.mpr ⟨.comp .query (.prim (.cons false)), fun x => by simp⟩

/-- The right component of a join is polynomial-time decidable relative to the join. -/
theorem inP_join_right (A B : Oracle) : InP (join A B) B :=
  inP_iff.mpr ⟨.comp .query (.prim (.cons true)), fun x => by simp⟩

/-- A join is polynomial-time decidable relative to any oracle deciding both components. -/
theorem inP_join {C A B : Lang} (hA : InP C A) (hB : InP C B) : InP C (join A B) := by
  obtain ⟨a, ha⟩ := inP_iff.mp hA
  obtain ⟨b, hb⟩ := inP_iff.mp hB
  refine inP_iff.mpr ⟨andP (lenLeP (constP [true]) idP)
    (selP idP (.comp b (.prim .tail)) (.comp a (.prim .tail))), fun x => ?_⟩
  rcases x with _ | ⟨c, x⟩
  · simp
  · cases c <;> simp [ha x, hb x]

/-- `NP^C` is closed under joins. -/
theorem inNP_join {C A B : Lang} (hA : InNP C A) (hB : InNP C B) : InNP C (join A B) := by
  obtain ⟨a, qa, sa, ha⟩ := inNP_iff_strict.mp hA
  obtain ⟨b, qb, sb, hb⟩ := inNP_iff_strict.mp hB
  let retag : OracleProg := .pair (.comp (.prim .tail) fstP) sndP
  refine inNP_iff.mpr ⟨andP (lenLeP (constP [true]) fstP)
    (selP fstP (.comp b retag) (.comp a retag)), qa.add qb, fun x => ?_⟩
  rcases x with _ | ⟨c, x⟩
  · simp
  · cases c
    · simp only [join_left, ha x, accepts_andP, accepts_lenLeP, runProg_prim_val, PrimOp.eval,
        fstWord_pairWord, accepts_selP, accepts_prim, wordToBool_cons, accepts_comp, retag,
        runProg_pair_val, runProg_comp_val, sndWord_pairWord, List.tail_cons]
      constructor
      · rintro ⟨w, hw⟩
        refine ⟨w, ?_, by simp [hw]⟩
        have h1 := sa C x w hw
        have h2 := qa.mono (Nat.le_add_right x.length 1)
        have h3 := qa.le_add_left qb (x.length + 1)
        simp only [List.length_cons]
        omega
      · rintro ⟨w, _, hw⟩
        exact ⟨w, by simpa using hw⟩
    · simp only [join_right, hb x, accepts_andP, accepts_lenLeP, runProg_prim_val, PrimOp.eval,
        fstWord_pairWord, accepts_selP, accepts_prim, wordToBool_cons, accepts_comp, retag,
        runProg_pair_val, runProg_comp_val, sndWord_pairWord, List.tail_cons]
      constructor
      · rintro ⟨w, hw⟩
        refine ⟨w, ?_, by simp [hw]⟩
        have h1 := sb C x w hw
        have h2 := qb.mono (Nat.le_add_right x.length 1)
        have h3 := qa.le_add_right qb (x.length + 1)
        simp only [List.length_cons]
        omega
      · rintro ⟨w, _, hw⟩
        exact ⟨w, by simpa using hw⟩

/-- The empty oracle is polynomial-time decidable relative to every oracle. -/
theorem inP_empty (A : Oracle) : InP A emptyOracle :=
  inP_iff.mpr ⟨constP [], fun x => by simp [emptyOracle]⟩

/-- Every language lies in `NP` relative to itself. -/
theorem inNP_self (L : Lang) : InNP L L := inP_sub_inNP (inP_self L)

/-- A many-one reduction to `K` yields a polynomial-time decision procedure relative to `K`. -/
theorem inP_of_manyOne {L K : Lang} (h : PolyManyOneRed L K) : InP K L := by
  obtain ⟨f, hf⟩ := h
  exact inP_iff.mpr ⟨.comp .query f, fun x => by simp [hf K x]⟩

/-- The first level of the oracle tower is `NP^A`: `Σ_1^{P,A} = NP^{P^A} = NP^A`. -/
theorem inSigmaP_one_iff (A : Oracle) (L : Lang) : InSigmaP 1 A L ↔ InNP A L :=
  ⟨fun ⟨_, hB, hL⟩ => inNP_of_inP_oracle hB hL, fun h => ⟨A, inP_self A, h⟩⟩

/-- `Σ_k^{P,A} ⊆ Σ_{k+1}^{P,A}`. -/
theorem inSigmaP_succ {k : Nat} {A : Oracle} {L : Lang} (h : InSigmaP k A L) :
    InSigmaP (k + 1) A L :=
  ⟨L, h, inNP_self L⟩

/-- Monotonicity of the levels `Σ_k^{P,A}` in `k`. -/
theorem inSigmaP_mono {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) {A : Oracle} {L : Lang}
    (h : InSigmaP k₁ A L) : InSigmaP k₂ A L := by
  induction k₂, hk using Nat.le_induction with
  | base => exact h
  | succ k hk ih => exact inSigmaP_succ ih

/-- Oracle monotonicity of the tower: `B ∈ P^C` gives `Σ_k^{P,B} ⊆ Σ_k^{P,C}`. -/
theorem inSigmaP_oracle_trans {C B : Lang} (hB : InP C B) :
    ∀ {k : Nat} {L : Lang}, InSigmaP k B L → InSigmaP k C L
  | 0, _, h => inP_trans hB h
  | _ + 1, _, ⟨D, hD, hL⟩ => ⟨D, inSigmaP_oracle_trans hB hD, hL⟩

/-- `Π_k^{P,A} ⊆ Σ_{k+1}^{P,A}`. -/
theorem inPiP_sub_inSigmaP_succ {k : Nat} {A : Oracle} {L : Lang} (h : InPiP k A L) :
    InSigmaP (k + 1) A L := by
  refine ⟨compLang L, h, ?_⟩
  have := inP_sub_inNP (inP_compl (inP_self (compLang L)))
  simpa using this

/-- Joining with the empty oracle on the left does not change any level of the tower. -/
theorem inSigmaP_join_empty_iff (A : Oracle) (k : Nat) (L : Lang) :
    InSigmaP k (join emptyOracle A) L ↔ InSigmaP k A L :=
  ⟨inSigmaP_oracle_trans (inP_join (inP_empty A) (inP_self A)),
    inSigmaP_oracle_trans (inP_join_right emptyOracle A)⟩

/-! ## Section 5: The Universal `NP` Language `univNP` -/

/-- The decision bit of the universal step on a well-formed instance
`pairWord code (pairWord x (pairWord wpad cpad))` and witness `w`. -/
@[simp] theorem evalBit_pair (acc : OracleProg → Word → Bool) (code x wpad cpad w : Word) :
    evalBit acc (pairWord (pairWord code (pairWord x (pairWord wpad cpad))) w) =
      (decide (w.length ≤ wpad.length) &&
        (decide ((clock (decodeProg code)).eval (pairWord x w).length ≤ cpad.length) &&
          acc (decodeProg code) (pairWord x w))) := by
  simp [evalBit, evalGuard, evalProg, evalArg, Bool.and_assoc]

/-- Accepted witnesses of the universal step are no longer than the instance. -/
theorem evalBit_witness_le {acc : OracleProg → Word → Bool} {inst w : Word}
    (h : evalBit acc (pairWord inst w) = true) : w.length ≤ inst.length := by
  simp only [evalBit, evalGuard, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
    decide_eq_true_eq] at h
  have h1 := fstWord_length_le (sndWord (sndWord inst))
  have h2 := sndWord_length_le (sndWord inst)
  have h3 := sndWord_length_le inst
  omega

/-- Acceptance of the universal step. -/
theorem accepts_eval (A : Oracle) (z : Word) :
    accepts .eval A z = evalBit (fun q y => accepts q A y) z := by
  show wordToBool (runProg .eval A z).val = _
  rw [runProg_eval_val, wordToBool_singleton]

/-- Universal `NP^S` language: instances `pairWord code (pairWord x (pairWord wpad cpad))` such
that the decoded verifier accepts `pairWord x w` on oracle `S` for some witness `w` within the
witness budget `|wpad|`, with syntactic clock within the clock budget `|cpad|`. -/
def univNPRel (S : Oracle) : Lang := fun inst =>
  (allWordsLe inst.length).any (fun w => evalBit (fun q y => accepts q S y) (pairWord inst w))

/-- Membership in `univNPRel S` is existence of an accepted witness. -/
theorem univNPRel_iff (S : Oracle) (inst : Word) :
    univNPRel S inst = true ↔
      ∃ w : Word, evalBit (fun q y => accepts q S y) (pairWord inst w) = true := by
  simp only [univNPRel, List.any_eq_true, mem_allWordsLe]
  exact ⟨fun ⟨w, _, h⟩ => ⟨w, h⟩, fun ⟨w, h⟩ => ⟨w, evalBit_witness_le h, h⟩⟩

/-- The universal `NP` language `univNP`, playing the role of `SAT`: it is a fixed language,
independent of every oracle. -/
def univNP : Lang := univNPRel emptyOracle

/-- **`univNPRel S` is `≤_m^p`-hard for `NP^S`.** Every `NP^S` language many-one reduces to it by
a reduction that pads the input with the code of its verifier and unary budgets. -/
theorem univNPRel_hard (S : Oracle) {L : Lang} (h : InNP S L) :
    PolyManyOneRed L (univNPRel S) := by
  obtain ⟨p, q, hs, hp⟩ := inNP_iff_strict.mp h
  refine ⟨.pair (constP (codeOf p)) (.pair idP (.pair (.prim (.pad q))
    (.prim (.pad ((clock p).comp (((PolyBound.const 2).mul PolyBound.lin).add q)))))),
    fun O x => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [hp x, univNPRel_iff]
  simp only [runProg_pair_val, runProg_prim_val, PrimOp.eval, evalBit_pair, decodeProg_codeOf,
    unary_length, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨w, hw⟩
    have hwl := hs S x w hw
    refine ⟨w, hwl, (clock p).eval_le_comp _ ?_, hw⟩
    have h1 := PolyBound.eval_add_le ((PolyBound.const 2).mul PolyBound.lin) q x.length
    simp only [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_lin] at h1
    simp only [pairWord_length]
    omega
  · rintro ⟨w, _, _, hw⟩
    exact ⟨w, hw⟩

/-- **`univNP` is `≤_m^p`-hard for `NP`.** -/
theorem univNP_hard {L : Lang} (h : InNP emptyOracle L) : PolyManyOneRed L univNP :=
  univNPRel_hard emptyOracle h

/-- **`univNPRel S ∈ NP^S`.** The universal step is itself a polynomially clocked verifier for
`univNPRel S` relative to `S`; hence `univNPRel S` is `≤_m^p`-complete for `NP^S`. -/
theorem univNPRel_inNP (S : Oracle) : InNP S (univNPRel S) := by
  refine inNP_iff.mpr ⟨.eval, PolyBound.lin, fun inst => ?_⟩
  rw [univNPRel_iff]
  simp only [accepts_eval, PolyBound.eval_lin]
  exact ⟨fun ⟨w, h⟩ => ⟨w, Nat.le_succ_of_le (evalBit_witness_le h), h⟩,
    fun ⟨w, _, h⟩ => ⟨w, h⟩⟩

/-- **`univNP ∈ NP`.** -/
theorem univNP_inNP : InNP emptyOracle univNP := univNPRel_inNP emptyOracle

/-! ## Section 6: Extended Low Hierarchy and Relativized Low Hierarchy -/

/-- **Extended low hierarchy `EL_k`** (Balcázar–Book–Schöning): `A ∈ EL_k` iff
`Σ_k^{P,A} ⊆ Σ_{k-1}^{P, A ⊕ SAT}`, with `univNP` in the role of `SAT`. The hierarchy starts at
`k = 1`, where the condition reads `NP^A ⊆ P^{A ⊕ SAT}`. -/
def InEL (k : Nat) (A : Oracle) : Prop :=
  ∀ L : Lang, InSigmaP k A L → InSigmaP (k - 1) (join A univNP) L

/-- `EL_1` unfolded: `NP^A ⊆ P^{A ⊕ SAT}`. -/
theorem inEL_one_iff (A : Oracle) :
    InEL 1 A ↔ ∀ L : Lang, InNP A L → InP (join A univNP) L :=
  ⟨fun h L hL => h L ((inSigmaP_one_iff A L).mpr hL),
    fun h L hL => h L ((inSigmaP_one_iff A L).mp hL)⟩

/-- `EL_2` unfolded: `Σ_2^{P,A} ⊆ NP^{A ⊕ SAT}`. -/
theorem inEL_two_iff (A : Oracle) :
    InEL 2 A ↔ ∀ L : Lang, InSigmaP 2 A L → InNP (join A univNP) L :=
  ⟨fun h L hL => (inSigmaP_one_iff _ L).mp (h L hL),
    fun h L hL => (inSigmaP_one_iff _ L).mpr (h L hL)⟩

/-- `EL_3` unfolded: `Σ_3^{P,A} ⊆ Σ_2^{P, A ⊕ SAT}`. -/
theorem inEL_three_iff (A : Oracle) :
    InEL 3 A ↔ ∀ L : Lang, InSigmaP 3 A L → InSigmaP 2 (join A univNP) L := Iff.rfl

/-- **Relativized Schöning low hierarchy `L_k^A`:** `B ∈ NP^A` and `Σ_k^{P, A ⊕ B} ⊆ Σ_k^{P,A}`. -/
def InLowRel (A : Oracle) (k : Nat) (B : Lang) : Prop :=
  InNP A B ∧ ∀ L : Lang, InSigmaP k (join A B) L → InSigmaP k A L

/-- `L_1^A ⊆ NP^A ∩ co-NP^A`: a set that is low for `NP^A` has its complement in `NP^A`. -/
theorem inLowRel_one_sub {A : Oracle} {B : Lang} (h : InLowRel A 1 B) :
    InNP A B ∧ InCoNP A B := by
  refine ⟨h.1, (inSigmaP_one_iff A _).mp (h.2 _ ?_)⟩
  exact (inSigmaP_one_iff _ _).mpr (inP_sub_inNP (inP_compl (inP_join_right A B)))

/-- **Monotonicity of the extended low hierarchy:** `EL_k ⊆ EL_{k+1}` for `k ≥ 1`. -/
theorem inEL_succ {k : Nat} (hk : 1 ≤ k) {A : Oracle} (h : InEL k A) : InEL (k + 1) A := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rintro L ⟨B, hB, hLB⟩
  exact ⟨B, h B hB, hLB⟩

/-- **Monotonicity of the extended low hierarchy:** `EL_1 ⊆ EL_2 ⊆ EL_3 ⊆ ...`. -/
theorem inEL_mono {k₁ k₂ : Nat} (h1 : 1 ≤ k₁) (hk : k₁ ≤ k₂) {A : Oracle} (h : InEL k₁ A) :
    InEL k₂ A := by
  induction k₂, hk using Nat.le_induction with
  | base => exact h
  | succ k hk ih => exact inEL_succ (Nat.le_trans h1 hk) ih

/-- **`P ⊆ EL_1`.** -/
theorem inP_sub_EL1 {A : Oracle} (h : InP emptyOracle A) : InEL 1 A := by
  refine (inEL_one_iff A).mpr (fun L hL => ?_)
  exact inP_trans (inP_join_right A univNP)
    (inP_of_manyOne (univNP_hard (inNP_of_inP_oracle h hL)))

/-- For `A ∈ NP` and `j ≥ 1`: `Σ_j^{P, A ⊕ SAT} = Σ_{j+1}^P`. -/
theorem inSigmaP_join_univNP_iff {A : Oracle} (hA : InNP emptyOracle A) :
    ∀ (j : Nat), 1 ≤ j → ∀ L : Lang,
      InSigmaP j (join A univNP) L ↔ InSigmaP (j + 1) emptyOracle L
  | 0, h, _ => absurd h (by omega)
  | 1, _, L => by
    constructor
    · intro hL
      exact ⟨join A univNP, (inSigmaP_one_iff _ _).mpr (inNP_join hA univNP_inNP),
        (inSigmaP_one_iff _ L).mp hL⟩
    · rintro ⟨B, hB, hL⟩
      have hB' : InP (join A univNP) B := inP_trans (inP_join_right A univNP)
        (inP_of_manyOne (univNP_hard ((inSigmaP_one_iff _ B).mp hB)))
      exact (inSigmaP_one_iff _ L).mpr (inNP_of_inP_oracle hB' hL)
  | j + 2, _, L => by
    constructor
    · rintro ⟨B, hB, hL⟩
      exact ⟨B, (inSigmaP_join_univNP_iff hA (j + 1) (by omega) B).mp hB, hL⟩
    · rintro ⟨B, hB, hL⟩
      exact ⟨B, (inSigmaP_join_univNP_iff hA (j + 1) (by omega) B).mpr hB, hL⟩

/-- **`EL_k ∩ NP = L_k` for `k ≥ 2`.** For `A ∈ NP`, membership in the extended low hierarchy
agrees with membership in Schöning's low hierarchy `L_k = {A ∈ NP | Σ_k^{P,A} ⊆ Σ_k^P}`. -/
theorem inEL_inter_NP_eq_lowLevel {k : Nat} (hk : 2 ≤ k) {A : Oracle}
    (hA : InNP emptyOracle A) : InEL k A ↔ InLowRel emptyOracle k A := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have key := inSigmaP_join_univNP_iff hA (j + 1) (by omega)
  constructor
  · intro h
    exact ⟨hA, fun L hL => (key L).mp (h L ((inSigmaP_join_empty_iff A (j + 2) L).mp hL))⟩
  · rintro ⟨_, h⟩ L hL
    exact (key L).mpr (h L ((inSigmaP_join_empty_iff A (j + 2) L).mpr hL))

/-- At the first level only one inclusion holds unconditionally: `L_1 ⊆ EL_1`. -/
theorem lowRel_one_sub_EL1 {A : Oracle} (h : InLowRel emptyOracle 1 A) : InEL 1 A := by
  refine (inEL_one_iff A).mpr (fun L hL => ?_)
  have h1 : InNP emptyOracle L := (inSigmaP_one_iff _ L).mp
    (h.2 L ((inSigmaP_join_empty_iff A 1 L).mpr ((inSigmaP_one_iff A L).mpr hL)))
  exact inP_trans (inP_join_right A univNP) (inP_of_manyOne (univNP_hard h1))

/-! ## Section 7: Oracle Agreement up to the Query-Length Horizon -/

/-- Query-length horizon of a verifier `p` with witness bound `q`: a polynomial bounding the
length of every oracle query that `p` can ask on `pairWord x w` with `|w| ≤ q.eval |x|`. -/
def horizon (p : OracleProg) (q : PolyBound) : PolyBound :=
  (clock p).comp (((PolyBound.const 2).mul PolyBound.lin).add q)

/-- The syntactic clock of a verifier on `pairWord x w` with a short witness is within the
horizon at `|x|`. -/
theorem clock_pair_le_horizon (p : OracleProg) (q : PolyBound) {x w : Word}
    (hw : w.length ≤ q.eval x.length) :
    (clock p).eval (pairWord x w).length ≤ (horizon p q).eval x.length := by
  refine (clock p).eval_le_comp _ ?_
  have h1 := PolyBound.eval_add_le ((PolyBound.const 2).mul PolyBound.lin) q x.length
  simp only [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_lin] at h1
  simp only [pairWord_length]
  omega

/-- Two oracles that agree on all words up to the syntactic clock of `p` on `y` induce the same
decision of `p` on `y`. -/
theorem accepts_congr_of_agree {p : OracleProg} {O₁ O₂ : Oracle} {y : Word}
    (h : ∀ v : Word, v.length ≤ (clock p).eval y.length → O₁ v = O₂ v) :
    accepts p O₂ y = accepts p O₁ y := by
  unfold accepts
  rw [runProg_oracle_congr p O₁ O₂ y (fun v hv => h v
    (Nat.le_trans ((runProg_bounded p O₁ y).2.2 v hv) (runProg_steps_le_clock p O₁ y)))]

/-- One direction of `verifier_agree`. -/
theorem verifier_agree_imp {p : OracleProg} {q : PolyBound}
    (hs : ∀ (B : Oracle) (x w : Word), accepts p B (pairWord x w) = true →
      w.length ≤ q.eval x.length)
    {O₁ O₂ : Oracle} {x : Word}
    (h : ∀ v : Word, v.length ≤ (horizon p q).eval x.length → O₁ v = O₂ v) :
    (∃ w : Word, accepts p O₁ (pairWord x w) = true) →
      ∃ w : Word, accepts p O₂ (pairWord x w) = true := by
  rintro ⟨w, hw⟩
  refine ⟨w, ?_⟩
  rw [accepts_congr_of_agree (O₁ := O₁) (fun v hv => h v
    (Nat.le_trans hv (clock_pair_le_horizon p q (hs O₁ x w hw))))]
  exact hw

/-- **Horizon agreement.** For a strict verifier, two oracles that agree on all words up to the
query-length horizon at `|x|` have accepted witnesses for exactly the same inputs `x`. -/
theorem verifier_agree {p : OracleProg} {q : PolyBound}
    (hs : ∀ (B : Oracle) (x w : Word), accepts p B (pairWord x w) = true →
      w.length ≤ q.eval x.length)
    {O₁ O₂ : Oracle} {x : Word}
    (h : ∀ v : Word, v.length ≤ (horizon p q).eval x.length → O₁ v = O₂ v) :
    (∃ w : Word, accepts p O₁ (pairWord x w) = true) ↔
      ∃ w : Word, accepts p O₂ (pairWord x w) = true :=
  ⟨verifier_agree_imp hs h, verifier_agree_imp hs (fun v hv => (h v hv).symm)⟩

/-! ## Section 8: Flagship Upper Bound 1 — `TALLY ⊆ EL_1 ⊆ EL_2` -/

/-- A tally set contains only unary words. -/
def IsTally (T : Lang) : Prop := ∀ w : Word, T w = true → ∀ b ∈ w, b = true

/-- Prefix table of a language on unary words: bit `i` records membership of `1^i`, for
`i < m`. -/
def tallyTable (T : Lang) (m : Nat) : Word := (List.range m).map (fun i => T (unary i))

/-- Looking up a short word in the prefix table of a tally set recovers the set. -/
theorem tallyGet_tallyTable {T : Lang} (hT : IsTally T) {m : Nat} {v : Word}
    (hv : v.length < m) : tallyGet (tallyTable T m) v = T v := by
  unfold tallyGet
  by_cases hu : v.all id = true
  · have hv' := eq_unary_of_all hu
    rw [hu, Bool.true_and]
    conv_rhs => rw [hv']
    simp [tallyTable, List.getD_eq_getElem?_getD, List.getElem?_range hv]
  · have hf : T v = false := by
      by_contra hne
      have ht : T v = true := by simpa using hne
      exact hu (List.all_eq_true.mpr (fun b hb => by simp [hT v ht b hb]))
    simp [hu, hf]

/-- Loop body of the prefix-table builder: on `pairWord x acc`, append to the accumulator the
answer of the left half of the oracle on the unary word `1^{|acc|}`. -/
def tallyBody : OracleProg :=
  .comp (.prim .app)
    (.pair sndP (.comp .query (.comp (.prim (.cons false)) (.comp (.prim .ones) sndP))))

/-- After `k` rounds the prefix-table loop holds the left-oracle answers on `1^0, …, 1^{k-1}`. -/
theorem tallyFold_val (O : Oracle) (x : Word) : ∀ k : Nat, k ≤ x.length + 1 →
    (foldRun (runProg tallyBody O) x k).val = (List.range k).map (fun i => O (false :: unary i))
  | 0, _ => rfl
  | k + 1, h => by
    have ih := tallyFold_val O x k (by omega)
    have hb : ∀ a : Word, (runProg tallyBody O (pairWord x a)).val =
        a ++ [O (false :: unary a.length)] := by
      intro a
      simp [tallyBody]
    simp only [foldRun, ih, hb, List.length_map, List.length_range]
    rw [List.range_succ, List.map_append, List.take_of_length_le]
    · rfl
    · simp only [List.length_append, List.length_map, List.length_range, List.length_cons,
        List.length_nil]
      omega

/-- **Flagship Upper Bound 1 (`TALLY ⊆ EL_1`).** Every tally set `T` satisfies
`NP^T ⊆ P^{T ⊕ SAT}`: the deterministic machine queries `T` on the unary strings up to the
query-length horizon, packs the answers into a prefix table, and asks `univNP` a single
question about the table-driven verifier. -/
theorem ah92_tally_subset_EL1 {T : Lang} (hT : IsTally T) : InEL 1 T := by
  refine (inEL_one_iff T).mpr (fun L hL => ?_)
  obtain ⟨p, q, hs, hp⟩ := inNP_iff_strict.mp hL
  have hV : ∀ (τ x w : Word),
      accepts (ctxVerifier (.prim .tallyBit) p) emptyOracle (pairWord (pairWord τ x) w) =
        accepts p (fun v => tallyGet τ v) (pairWord x w) := by
    intro τ x w
    simp
  obtain ⟨f, hf⟩ := univNP_hard (inNP_npLang emptyOracle (ctxVerifier (.prim .tallyBit) p) q)
  refine inP_iff.mpr ⟨.comp .query (.comp (.prim (.cons true)) (.comp f
    (.pair (.comp (.fold tallyBody) (.prim (.pad ((horizon p q).add (PolyBound.const 1)))))
      idP))), fun x => ?_⟩
  have hτ : (runProg (.comp (.fold tallyBody)
      (.prim (.pad ((horizon p q).add (PolyBound.const 1))))) (join T univNP) x).val =
      tallyTable T (((horizon p q).add (PolyBound.const 1)).eval x.length) := by
    rw [runProg_comp_val, runProg_fold_val, tallyFold_val _ _ _ (Nat.le_succ _)]
    simp [tallyTable]
  simp only [accepts_comp, runProg_comp_val, runProg_pair_val, runProg_prim_val, PrimOp.eval,
    accepts_query, join_right, hτ, ← hf (join T univNP)]
  apply Bool.eq_iff_iff.mpr
  rw [hp x, npLang_iff]
  have hagree : ∀ v : Word, v.length ≤ (horizon p q).eval x.length → T v =
      (fun v => tallyGet (tallyTable T (((horizon p q).add (PolyBound.const 1)).eval x.length))
        v) v := by
    intro v hv
    have h1 := PolyBound.eval_add_le (horizon p q) (PolyBound.const 1) x.length
    simp only [PolyBound.eval_const] at h1
    exact (tallyGet_tallyTable hT (by omega)).symm
  rw [verifier_agree hs hagree]
  simp only [hV]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w, Nat.le_trans (hs _ x w hw) (q.mono ?_), hw⟩
    simp only [pairWord_length]
    omega
  · rintro ⟨w, _, hw⟩
    exact ⟨w, hw⟩

/-- **Flagship Upper Bound 1 (`TALLY ⊆ EL_1 ⊆ EL_2`).** Every tally set lies in both `EL_1` and
`EL_2`. -/
theorem ah92_tally_subset_EL1_and_EL2 {T : Lang} (hT : IsTally T) : InEL 1 T ∧ InEL 2 T :=
  ⟨ah92_tally_subset_EL1 hT, inEL_succ (Nat.le_refl 1) (ah92_tally_subset_EL1 hT)⟩

/-! ## Section 9: Flagship Upper Bound 2 — `SPARSE ⊆ EL_3` -/

/-- Census of a language: the number of its words of length at most `m`. -/
def censusLe (S : Lang) (m : Nat) : Nat := ((allWordsLe m).filter S).length

/-- A sparse set has polynomially bounded census. -/
def IsSparse (S : Lang) : Prop := ∃ c d : Nat, ∀ m : Nat, censusLe S m ≤ c * (m + 1) ^ d + c

/-- Canonical table of a language up to length `m`: the packed list of all its words of length
at most `m`. -/
def sparseTable (S : Lang) (m : Nat) : Word := packTable ((allWordsLe m).filter S)

/-- The canonical table contains exactly the members of length at most `m`. -/
theorem tableMem_sparseTable (S : Lang) (m : Nat) (v : Word) :
    tableMem (sparseTable S m) v = (decide (v.length ≤ m) && S v) := by
  rw [sparseTable, tableMem_packTable]
  simp [List.mem_filter, mem_allWordsLe]

/-- The canonical table occupies at most `censusLe S m * (2 * m + 2)` bits. -/
theorem sparseTable_length_le (S : Lang) (m : Nat) :
    (sparseTable S m).length ≤ censusLe S m * (2 * m + 2) :=
  packTable_length_le m _ (fun _ hw => mem_allWordsLe.mp (List.mem_filter.mp hw).1)

/-- Polynomial bound on the canonical table of a sparse set with census bound
`c * (m + 1) ^ d + c`. -/
theorem sparseTable_poly {S : Lang} {c d : Nat}
    (hS : ∀ m : Nat, censusLe S m ≤ c * (m + 1) ^ d + c) (m : Nat) :
    (sparseTable S m).length ≤ (PolyBound.mk (4 * c) (d + 1)).eval m := by
  have h1 := sparseTable_length_le S m
  have h2 := Nat.mul_le_mul_right (2 * m + 2) (hS m)
  have ha : 1 ≤ (m + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos m)
  have h3 := Nat.mul_le_mul_left (2 * c * (m + 1)) ha
  have h4 : (c * (m + 1) ^ d + c) * (2 * m + 2) ≤ 4 * c * (m + 1) ^ (d + 1) := by
    rw [Nat.pow_succ]
    nlinarith
  show (sparseTable S m).length ≤ 4 * c * (m + 1) ^ (d + 1)
  omega

/-- Membership in the language of a context-parameterized verifier built from a strict
verifier: the witness-length bound of the original verifier suffices. -/
theorem npLang_ctxVerifier_iff {r p : OracleProg} {q : PolyBound}
    (hs : ∀ (B : Oracle) (x w : Word), accepts p B (pairWord x w) = true →
      w.length ≤ q.eval x.length) (A : Oracle) (c y : Word) :
    npLang A (ctxVerifier r p) q (pairWord c y) = true ↔
      ∃ w : Word, accepts p (fun v => accepts r A (pairWord c v)) (pairWord y w) = true := by
  rw [npLang_iff]
  simp only [accepts_ctxVerifier]
  constructor
  · rintro ⟨w, _, hw⟩
    exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    refine ⟨w, Nat.le_trans (hs _ y w hw) (q.mono ?_), hw⟩
    simp only [pairWord_length]
    omega

/-- **Level agreement.** If the context handler answers like the oracle `B` on all words up to
the query-length horizon, then the context-parameterized language agrees with the `NP^B`
language `K` of the original strict verifier. -/
theorem ctx_level_agree {r p : OracleProg} {q : PolyBound}
    (hs : ∀ (B : Oracle) (x w : Word), accepts p B (pairWord x w) = true →
      w.length ≤ q.eval x.length) {A B : Oracle} {K : Lang}
    (hK : ∀ y, K y = true ↔ ∃ w : Word, accepts p B (pairWord y w) = true) {c y : Word}
    (hag : ∀ v : Word, v.length ≤ (horizon p q).eval y.length →
      accepts r A (pairWord c v) = B v) :
    npLang A (ctxVerifier r p) q (pairWord c y) = K y := by
  apply Bool.eq_iff_iff.mpr
  rw [npLang_ctxVerifier_iff hs, hK y]
  exact verifier_agree hs hag

/-- Verifier for table incorrectness: on `pairWord (pairWord μ τ) w` with the set `S` on the
left half of the oracle, accept iff `w` witnesses a disagreement between the table `τ` and `S`
(a listed non-member, or an unlisted member of length at most `|μ|`). -/
def tableChk : OracleProg :=
  selP (.comp (.prim .inTable) (.pair (.comp sndP fstP) sndP))
    (notP (.comp .query (.comp (.prim (.cons false)) sndP)))
    (andP (lenLeP sndP (.comp fstP fstP)) (.comp .query (.comp (.prim (.cons false)) sndP)))

/-- Acceptance of the table-incorrectness verifier. -/
theorem accepts_tableChk (S U : Oracle) (μ τ w : Word) :
    accepts tableChk (join S U) (pairWord (pairWord μ τ) w) =
      if tableMem τ w = true then !S w else (decide (w.length ≤ μ.length) && S w) := by
  simp [tableChk]

/-- The `NP^{S ⊕ U}` language of incorrect tables: `pairWord μ τ` such that the table `τ`
disagrees with `S` on a listed word or on a word of length at most `|μ|`. -/
def tableBad (S U : Oracle) : Lang := npLang (join S U) tableChk PolyBound.lin

/-- A table that is not incorrect agrees with `S` on all words of length at most `|μ|`. -/
theorem tableBad_false_agree {S U : Oracle} {μ τ : Word}
    (h : tableBad S U (pairWord μ τ) = false) {v : Word} (hv : v.length ≤ μ.length) :
    tableMem τ v = S v := by
  have hne : ¬ ∃ w : Word, w.length ≤ PolyBound.lin.eval (pairWord μ τ).length ∧
      accepts tableChk (join S U) (pairWord (pairWord μ τ) w) = true := by
    rw [← npLang_iff]
    simp [tableBad] at h
    simp [h]
  have hv' : v.length ≤ PolyBound.lin.eval (pairWord μ τ).length := by
    simp only [PolyBound.eval_lin, pairWord_length]
    omega
  have h1 : ¬ accepts tableChk (join S U) (pairWord (pairWord μ τ) v) = true :=
    fun hacc => hne ⟨v, hv', hacc⟩
  rw [accepts_tableChk] at h1
  by_cases ht : tableMem τ v = true
  · simp only [ht, ↓reduceIte] at h1
    rw [ht]
    cases hS : S v
    · rw [hS] at h1
      exact absurd rfl h1
    · rfl
  · have ht' : tableMem τ v = false := by simpa using ht
    simp only [ht', Bool.false_eq_true, ↓reduceIte] at h1
    rw [ht']
    cases hS : S v
    · rfl
    · rw [hS] at h1
      exact absurd (by simp [hv]) h1

/-- The canonical table of `S` up to length `m` is never incorrect. -/
theorem tableBad_sparseTable (S U : Oracle) (m : Nat) :
    tableBad S U (pairWord (unary m) (sparseTable S m)) = false := by
  by_contra hne
  have ht : tableBad S U (pairWord (unary m) (sparseTable S m)) = true := by simpa using hne
  obtain ⟨w, _, hw⟩ := (npLang_iff _ _ _ _).mp ht
  rw [accepts_tableChk, tableMem_sparseTable] at hw
  by_cases hm : w.length ≤ m <;> cases hS : S w <;> simp [hm, hS] at hw

/-- Final `NP` verifier of the `EL_3` upper bound: on `pairWord x w` with `τ = fstWord w` and
`w₃ = sndWord w`, check on the left half of the oracle that the table `τ` is not incorrect up
to length `P.eval |x|`, and run `n` on `pairWord x w₃`, answering each query `v` by the right
half of the oracle on `pairWord τ v`. -/
def el3Verifier (P : PolyBound) (n : OracleProg) : OracleProg :=
  andP
    (notP (.comp .query (.comp (.prim (.cons false))
      (.pair (.comp (.prim (.pad P)) fstP) (.comp fstP sndP)))))
    (.comp (.handle (bitP (.comp .query (.prim (.cons true)))) n)
      (.pair (.comp fstP sndP) (.pair fstP (.comp sndP sndP))))

/-- Acceptance of the final `EL_3` verifier. -/
theorem accepts_el3Verifier (P : PolyBound) (n : OracleProg) (O C : Lang) (x w : Word) :
    accepts (el3Verifier P n) (join O C) (pairWord x w) =
      (!O (pairWord (unary (P.eval x.length)) (fstWord w)) &&
        accepts n (fun v => C (pairWord (fstWord w) v)) (pairWord x (sndWord w))) := by
  simp [el3Verifier]

/-- **Flagship Upper Bound 2 (`SPARSE ⊆ EL_3`).** Every sparse set `S` satisfies
`Σ_3^{P,S} ⊆ Σ_2^{P, S ⊕ SAT}`: the outer `NP` machine guesses the polynomial-size table of all
members of `S` up to the query-length horizon, certifies the table through one query to an
`NP^{S ⊕ SAT}` oracle for incorrect tables, and evaluates the remaining two levels with the
table hardcoded, the innermost level being absorbed into `univNP`. -/
theorem ah92_sparse_subset_EL3 {S : Lang} (hS : IsSparse S) : InEL 3 S := by
  obtain ⟨c, d, hcen⟩ := hS
  rintro L ⟨B2, ⟨B1, hB1, hB2⟩, hL⟩
  obtain ⟨n1, q1, s1, h1⟩ := inNP_iff_strict.mp ((inSigmaP_one_iff S B1).mp hB1)
  obtain ⟨n2, q2, s2, h2⟩ := inNP_iff_strict.mp hB2
  obtain ⟨n3, q3, s3, h3⟩ := inNP_iff_strict.mp hL
  obtain ⟨f1, hf1⟩ :=
    univNP_hard (inNP_npLang emptyOracle (ctxVerifier (.prim .inTable) n1) q1)
  obtain ⟨r2, hr2⟩ : ∃ r2 : OracleProg, r2 = .comp .query (.comp (.prim (.cons true)) f1) :=
    ⟨_, rfl⟩
  have hr2acc : ∀ τ v : Word, accepts r2 (join S univNP) (pairWord τ v) =
      npLang emptyOracle (ctxVerifier (.prim .inTable) n1) q1 (pairWord τ v) := by
    intro τ v
    rw [hr2, hf1 (join S univNP)]
    simp
  obtain ⟨P, hP⟩ : ∃ P : PolyBound,
      P = (horizon n1 q1).comp ((horizon n2 q2).comp (horizon n3 q3)) := ⟨_, rfl⟩
  have chain : ∀ x τ : Word, (∀ v : Word, v.length ≤ P.eval x.length → tableMem τ v = S v) →
      ((∃ w : Word, accepts n3
          (fun v => npLang (join S univNP) (ctxVerifier r2 n2) q2 (pairWord τ v))
          (pairWord x w) = true) ↔ L x = true) := by
    intro x τ hτ
    rw [h3 x]
    refine verifier_agree s3 (fun y hy => ?_)
    refine ctx_level_agree s2 h2 (fun y' hy' => ?_)
    rw [hr2acc]
    refine ctx_level_agree s1 h1 (fun v hv => ?_)
    simp only [accepts_prim, PrimOp.eval, fstWord_pairWord, sndWord_pairWord,
      wordToBool_singleton]
    refine hτ v ?_
    rw [hP]
    exact Nat.le_trans hv (PolyBound.eval_le_comp _ _
      (Nat.le_trans hy' (PolyBound.eval_le_comp _ _ hy)))
  refine ⟨join (tableBad S univNP) (npLang (join S univNP) (ctxVerifier r2 n2) q2),
    (inSigmaP_one_iff _ _).mpr (inNP_join (inNP_npLang _ _ _) (inNP_npLang _ _ _)), ?_⟩
  refine inNP_iff.mpr ⟨el3Verifier P n3,
    ((PolyBound.const 2).mul ((PolyBound.mk (4 * c) (d + 1)).comp P)).add
      (q3.add (PolyBound.const 2)), fun x => ?_⟩
  simp only [accepts_el3Verifier, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · intro hx
    obtain ⟨w3, hw3⟩ := (chain x (sparseTable S (P.eval x.length)) (fun v hv => by
      rw [tableMem_sparseTable]
      simp [hv])).mpr hx
    refine ⟨pairWord (sparseTable S (P.eval x.length)) w3, ?_, ?_, ?_⟩
    · have hw3l := s3 _ x w3 hw3
      have ht := sparseTable_poly hcen (P.eval x.length)
      have hc := PolyBound.eval_comp_le (PolyBound.mk (4 * c) (d + 1)) P x.length
      have e1 := PolyBound.eval_add_le
        ((PolyBound.const 2).mul ((PolyBound.mk (4 * c) (d + 1)).comp P))
        (q3.add (PolyBound.const 2)) x.length
      have e2 := PolyBound.eval_add_le q3 (PolyBound.const 2) x.length
      simp only [PolyBound.eval_mul, PolyBound.eval_const] at e1 e2
      simp only [pairWord_length]
      omega
    · simp only [fstWord_pairWord]
      exact tableBad_sparseTable S univNP _
    · simpa only [fstWord_pairWord, sndWord_pairWord] using hw3
  · rintro ⟨w, _, hbad, hacc⟩
    exact (chain x (fstWord w) (fun v hv => tableBad_false_agree hbad
      (by simpa using hv))).mp ⟨sndWord w, hacc⟩

/-! ## Section 10: The Relativized First Level `L_1^A = NP^A ∩ co-NP^A` -/

/-- Truth value of a word guarded by a Boolean condition. -/
theorem wordToBool_ite_nil (c : Bool) (v : Word) :
    wordToBool (if c = true then v else []) = (c && wordToBool v) := by
  cases c <;> simp

/-- Acceptance of an oracle subroutine call: every handler reply along the query trace must be
at most one bit long, and the inner program must accept against the handler oracle. -/
theorem accepts_handle (r n : OracleProg) (A : Oracle) (z : Word) :
    accepts (.handle r n) A z =
      ((runProg n (fun q => accepts r A (pairWord (fstWord z) q)) (sndWord z)).queries.all
          (fun q => decide ((runProg r A (pairWord (fstWord z) q)).val.length ≤ 1)) &&
        accepts n (fun q => accepts r A (pairWord (fstWord z) q)) (sndWord z)) := by
  show wordToBool (runProg (.handle r n) A z).val = _
  rw [runProg_handle_val]
  exact wordToBool_ite_nil _ _

/-- Certificate entry looked up by the certificate handler: on `pairWord τ (b :: v)`, the value
stored in the table `τ` under the key `v`. -/
def certE : OracleProg := .comp (.prim .assoc) (.pair fstP (.comp (.prim .tail) sndP))

/-- Verifier input assembled by the certificate handler: on `pairWord τ (b :: v)`, the pair of
`v` and the certificate stored under `v` (the stored value without its leading answer bit). -/
def certW : OracleProg := .pair (.comp (.prim .tail) sndP) (.comp (.prim .tail) certE)

/-- **Certificate handler.** On `pairWord τ z` it answers the query `z` to `A ⊕ B` using only
the oracle `A` and the certificate table `τ`: left-half queries are passed to `A`; a right-half
query `v` is answered by the answer bit stored under `v`, provided the stored certificate is
accepted by the `NP^A` verifier `pb` of `B` (answer `true`) or by the `NP^A` verifier `pc` of
the complement of `B` (answer `false`); otherwise the handler fails with a two-bit reply. -/
def certHandler (pb pc : OracleProg) : OracleProg :=
  selP sndP
    (selP (selP certE (.comp pb certW) (.comp pc certW)) (bitP certE) (constP [false, false]))
    (bitP (andP (lenLeP (constP [true]) sndP) (.comp .query (.comp (.prim .tail) sndP))))

/-- Reply of the certificate handler to the query `z` with certificate table `τ`. -/
def certReply (pb pc : OracleProg) (A : Oracle) (τ : Word) : Word → Word
  | [] => [false]
  | false :: v => [A v]
  | true :: v =>
    if (if wordToBool (tableAssoc τ v) = true
        then accepts pb A (pairWord v (tableAssoc τ v).tail)
        else accepts pc A (pairWord v (tableAssoc τ v).tail)) = true
    then [wordToBool (tableAssoc τ v)] else [false, false]

/-- The certificate handler computes `certReply`. -/
theorem runProg_certHandler_val (pb pc : OracleProg) (A : Oracle) (τ z : Word) :
    (runProg (certHandler pb pc) A (pairWord τ z)).val = certReply pb pc A τ z := by
  rcases z with _ | ⟨b, v⟩
  · simp [certHandler, runProg_selP_val, certReply]
  · cases b
    · simp [certHandler, runProg_selP_val, certReply]
    · simp [certHandler, runProg_selP_val, certReply, certE, certW]

/-- **Soundness of certificates.** A reply of at most one bit agrees with `A ⊕ B`, provided the
two verifiers only accept correct certificates. -/
theorem certReply_sound {pb pc : OracleProg} {A B : Oracle} {τ z : Word}
    (hb : ∀ v c : Word, accepts pb A (pairWord v c) = true → B v = true)
    (hc : ∀ v c : Word, accepts pc A (pairWord v c) = true → B v = false)
    (hv : (certReply pb pc A τ z).length ≤ 1) :
    wordToBool (certReply pb pc A τ z) = join A B z := by
  rcases z with _ | ⟨b, v⟩
  · rfl
  · cases b
    · simp [certReply]
    · have hdef : certReply pb pc A τ (true :: v) =
          if (if wordToBool (tableAssoc τ v) = true
              then accepts pb A (pairWord v (tableAssoc τ v).tail)
              else accepts pc A (pairWord v (tableAssoc τ v).tail)) = true
          then [wordToBool (tableAssoc τ v)] else [false, false] := rfl
      rw [hdef] at hv ⊢
      by_cases hok : (if wordToBool (tableAssoc τ v) = true
          then accepts pb A (pairWord v (tableAssoc τ v).tail)
          else accepts pc A (pairWord v (tableAssoc τ v).tail)) = true
      · simp only [hok, ↓reduceIte, wordToBool_singleton, join_right]
        by_cases ha : wordToBool (tableAssoc τ v) = true
        · simp only [ha, ↓reduceIte] at hok
          rw [ha, hb v _ hok]
        · have ha' : wordToBool (tableAssoc τ v) = false := by simpa using ha
          simp only [ha', Bool.false_eq_true, ↓reduceIte] at hok
          rw [ha', hc v _ hok]
      · have hok' : (if wordToBool (tableAssoc τ v) = true
            then accepts pb A (pairWord v (tableAssoc τ v).tail)
            else accepts pc A (pairWord v (tableAssoc τ v).tail)) = false := by
          simpa using hok
        simp only [hok', Bool.false_eq_true, ↓reduceIte, List.length_cons,
          List.length_nil] at hv
        omega

/-- **Completeness of certificates.** With a table listing, for every key `k`, the answer bit
`B k` followed by a correct certificate, the handler replies with the one-bit answer of `A ⊕ B`
to every query whose tail is a listed key. -/
theorem certReply_complete {pb pc : OracleProg} {A B : Oracle} (cert : Word → Word)
    (hcert : ∀ v : Word, if B v = true then accepts pb A (pairWord v (cert v)) = true
      else accepts pc A (pairWord v (cert v)) = true)
    {ks : List Word} {z : Word} (hz : z.tail ∈ ks) :
    certReply pb pc A (packTable (ks.map (fun k => pairWord k (B k :: cert k)))) z =
      [join A B z] := by
  rcases z with _ | ⟨b, v⟩
  · rfl
  · cases b
    · rfl
    · have hlook := tableAssoc_packTable_map (fun k => B k :: cert k) (ks := ks) (q := v) hz
      have hc := hcert v
      simp only [certReply, hlook, wordToBool_cons, List.tail_cons, join_right]
      cases hB : B v
      · rw [hB] at hc
        simp only [Bool.false_eq_true, ↓reduceIte] at hc ⊢
        simp [hc]
      · rw [hB] at hc
        simp only [↓reduceIte] at hc ⊢
        simp [hc]

/-- **`NP^{A ⊕ B} ⊆ NP^A` for `B ∈ NP^A ∩ co-NP^A`.** The `NP^A` machine guesses the witness
together with a table of certified answers to the queries about `B`, and simulates the
`NP^{A ⊕ B}` verifier against the certificate handler; a missing or incorrect certificate makes
the handler, and hence the whole simulation, fail. -/
theorem inNP_of_np_coNP_oracle {A B L : Lang} (hB : InNP A B) (hC : InCoNP A B)
    (hL : InNP (join A B) L) : InNP A L := by
  obtain ⟨pb, qb, sb, hb⟩ := inNP_iff_strict.mp hB
  obtain ⟨pc, qc, sc, hc⟩ := inNP_iff_strict.mp hC
  obtain ⟨n, qn, sn, hn⟩ := inNP_iff_strict.mp hL
  have hbs : ∀ v c : Word, accepts pb A (pairWord v c) = true → B v = true :=
    fun v c h => (hb v).mpr ⟨c, h⟩
  have hcs : ∀ v c : Word, accepts pc A (pairWord v c) = true → B v = false := by
    intro v c h
    have h1 := (hc v).mpr ⟨c, h⟩
    simpa [compLang] using h1
  have hex : ∀ v : Word, ∃ c : Word, if B v = true then accepts pb A (pairWord v c) = true
      else accepts pc A (pairWord v c) = true := by
    intro v
    cases hv : B v
    · have h1 : compLang B v = true := by simp [compLang, hv]
      obtain ⟨c, hc'⟩ := (hc v).mp h1
      exact ⟨c, by simp only [Bool.false_eq_true, ↓reduceIte]; exact hc'⟩
    · obtain ⟨c, hc'⟩ := (hb v).mp hv
      exact ⟨c, by simp only [↓reduceIte]; exact hc'⟩
  choose cert hcert using hex
  have hcertlen : ∀ v : Word, (cert v).length ≤ qb.eval v.length + qc.eval v.length := by
    intro v
    have h1 := hcert v
    cases hv : B v
    · rw [hv] at h1
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      exact Nat.le_trans (sc A v _ h1) (Nat.le_add_left _ _)
    · rw [hv] at h1
      simp only [↓reduceIte] at h1
      exact Nat.le_trans (sb A v _ h1) (Nat.le_add_right _ _)
  obtain ⟨EB, hEB⟩ : ∃ EB : PolyBound,
      EB = (((PolyBound.const 2).mul PolyBound.lin).add (PolyBound.const 1)).add (qb.add qc) :=
    ⟨_, rfl⟩
  obtain ⟨TB, hTB⟩ : ∃ TB : PolyBound,
      TB = PolyBound.lin.mul ((PolyBound.const 2).mul (EB.add (PolyBound.const 1))) := ⟨_, rfl⟩
  have hacc : ∀ x w' : Word,
      accepts (.comp (.handle (certHandler pb pc) n)
        (.pair (.comp sndP sndP) (.pair fstP (.comp fstP sndP)))) A (pairWord x w') =
      ((runProg n (fun q => wordToBool (certReply pb pc A (sndWord w') q))
          (pairWord x (fstWord w'))).queries.all
            (fun q => decide ((certReply pb pc A (sndWord w') q).length ≤ 1)) &&
        accepts n (fun q => wordToBool (certReply pb pc A (sndWord w') q))
          (pairWord x (fstWord w'))) := by
    intro x w'
    rw [accepts_comp, accepts_handle]
    simp only [runProg_pair_val, runProg_comp_val, runProg_prim_val, PrimOp.eval,
      fstWord_pairWord, sndWord_pairWord, accepts, runProg_certHandler_val]
  refine inNP_iff.mpr ⟨.comp (.handle (certHandler pb pc) n)
    (.pair (.comp sndP sndP) (.pair fstP (.comp fstP sndP))),
    ((PolyBound.const 2).mul qn).add ((TB.comp (horizon n qn)).add (PolyBound.const 2)),
    fun x => ?_⟩
  rw [hn x]
  constructor
  · rintro ⟨w, hw⟩
    have hwl := sn _ x w hw
    obtain ⟨ks, hks⟩ : ∃ ks : List Word,
        ks = (runProg n (join A B) (pairWord x w)).queries.map List.tail := ⟨_, rfl⟩
    obtain ⟨τ, hτ⟩ : ∃ τ : Word,
        τ = packTable (ks.map (fun k => pairWord k (B k :: cert k))) := ⟨_, rfl⟩
    have hrep : ∀ q ∈ (runProg n (join A B) (pairWord x w)).queries,
        certReply pb pc A τ q = [join A B q] := by
      intro q hq
      rw [hτ]
      exact certReply_complete cert hcert (by rw [hks]; exact List.mem_map.mpr ⟨q, hq, rfl⟩)
    have hrun : runProg n (fun q => wordToBool (certReply pb pc A τ q)) (pairWord x w) =
        runProg n (join A B) (pairWord x w) :=
      runProg_oracle_congr n (join A B) _ _ (fun q hq => by rw [hrep q hq]; simp)
    refine ⟨pairWord w τ, ?_, ?_⟩
    · have hH : ∀ q ∈ (runProg n (join A B) (pairWord x w)).queries,
          q.length ≤ (horizon n qn).eval x.length := fun q hq =>
        Nat.le_trans ((runProg_bounded n _ _).2.2 q hq)
          (Nat.le_trans (runProg_steps_le_clock n _ _) (clock_pair_le_horizon n qn hwl))
      have hcount : ks.length ≤ (horizon n qn).eval x.length := by
        rw [hks, List.length_map]
        exact Nat.le_trans (runProg_bounded n _ _).2.1
          (Nat.le_trans (runProg_steps_le_clock n _ _) (clock_pair_le_horizon n qn hwl))
      have hentry : ∀ e ∈ ks.map (fun k => pairWord k (B k :: cert k)),
          e.length ≤ EB.eval ((horizon n qn).eval x.length) := by
        intro e he
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
        rw [hks] at hk
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hk
        have h1 := hH q hq
        have h2 : q.tail.length ≤ (horizon n qn).eval x.length := by
          rw [List.length_tail]
          omega
        have h3 := hcertlen q.tail
        have h4 := qb.mono h2
        have h5 := qc.mono h2
        have e1 := PolyBound.eval_add_le ((PolyBound.const 2).mul PolyBound.lin)
          (PolyBound.const 1) ((horizon n qn).eval x.length)
        have e2 := PolyBound.eval_add_le qb qc ((horizon n qn).eval x.length)
        have e3 := PolyBound.eval_add_le
          (((PolyBound.const 2).mul PolyBound.lin).add (PolyBound.const 1)) (qb.add qc)
          ((horizon n qn).eval x.length)
        simp only [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_lin] at e1
        rw [hEB]
        simp only [pairWord_length, List.length_cons]
        omega
      have hpack := packTable_length_le _ _ hentry
      rw [List.length_map, ← hτ] at hpack
      have hmul := Nat.mul_le_mul_right (2 * EB.eval ((horizon n qn).eval x.length) + 2) hcount
      have t1 := PolyBound.eval_add_le EB (PolyBound.const 1) ((horizon n qn).eval x.length)
      have t2 : (horizon n qn).eval x.length *
          (2 * EB.eval ((horizon n qn).eval x.length) + 2) ≤
          TB.eval ((horizon n qn).eval x.length) := by
        rw [hTB]
        simp only [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_lin]
        simp only [PolyBound.eval_const] at t1
        exact Nat.mul_le_mul (Nat.le_succ _) (by omega)
      have t3 := TB.eval_comp_le (horizon n qn) x.length
      have f1 := PolyBound.eval_add_le ((PolyBound.const 2).mul qn)
        ((TB.comp (horizon n qn)).add (PolyBound.const 2)) x.length
      have f2 := PolyBound.eval_add_le (TB.comp (horizon n qn)) (PolyBound.const 2) x.length
      simp only [PolyBound.eval_mul, PolyBound.eval_const] at f1 f2
      simp only [pairWord_length]
      omega
    · rw [hacc]
      simp only [fstWord_pairWord, sndWord_pairWord, hrun]
      rw [Bool.and_eq_true]
      refine ⟨List.all_eq_true.mpr (fun q hq => ?_), ?_⟩
      · rw [hrep q hq]
        simp
      · have h1 : accepts n (fun q => wordToBool (certReply pb pc A τ q)) (pairWord x w) =
            accepts n (join A B) (pairWord x w) := by
          unfold accepts
          rw [hrun]
        rw [h1]
        exact hw
  · rintro ⟨w', _, hw'⟩
    rw [hacc, Bool.and_eq_true] at hw'
    obtain ⟨hval, hrun⟩ := hw'
    have hagree : ∀ q ∈ (runProg n (fun q => wordToBool (certReply pb pc A (sndWord w') q))
        (pairWord x (fstWord w'))).queries,
        (fun q => wordToBool (certReply pb pc A (sndWord w') q)) q = join A B q := by
      intro q hq
      have h1 := List.all_eq_true.mp hval q hq
      exact certReply_sound hbs hcs (by simpa using h1)
    have h2 := runProg_oracle_congr n _ (join A B) _ hagree
    refine ⟨fstWord w', ?_⟩
    unfold accepts at hrun ⊢
    rw [h2]
    exact hrun

/-- **`L_1^A = NP^A ∩ co-NP^A`.** A set is low for `NP^A` exactly when it and its complement
both lie in `NP^A`. -/
theorem inLowRel_one_iff (A : Oracle) (B : Lang) :
    InLowRel A 1 B ↔ InNP A B ∧ InCoNP A B :=
  ⟨inLowRel_one_sub, fun ⟨hB, hC⟩ => ⟨hB, fun L hL =>
    (inSigmaP_one_iff A L).mpr (inNP_of_np_coNP_oracle hB hC ((inSigmaP_one_iff _ L).mp hL))⟩⟩

end PNP.AH92

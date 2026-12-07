/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt

/-!
# Nondeterministic Word Programs, Clocked Padding, and Sparse Band Engine (`PNP.SFM78NondetMachineAndPaddingCore`)

This module establishes the concrete clocked nondeterministic machine model, alphabet-padding
and translational length-shift combinators, time-constructible clock programs, and sparse
diagonalization band machinery for our formalization of:

> Joel I. Seiferas, Michael J. Fischer, and Albert R. Meyer,
> *"Separating Nondeterministic Time Complexity Classes"*,
> *Journal of the ACM* **25**(1):146–167 (January 1978), `doi:10.1145/322047.322061`.

## Main Contents

1. **Binary Words, Unary Strings, Pairing, and Witness Enumeration (`Section 1`):**
   - Defines `Word := List Bool`, `Language := Word → Bool`, `unary n := List.replicate n true`,
     `isUnaryWord`, bit-interleaving pairing `mixNat`/`unmixFst`/`unmixSnd`, self-delimiting
     `pairNatWord`/`unpairNatWord`, and exact witness enumerators `wordsOfLen`/`wordsUpTo`
     satisfying `(wordsUpTo B).length + 1 = 2 ^ (B + 1)`.
2. **Alphabet-Padding and Translational Length-Shift Combinators (`Section 2`):**
   - Right-delimited exact-length padding `padWord m x := x ++ [false] ++ 1^(m - |x| - 1)` and
     exact parser `stripPad` / `unpadWord`, together with `padLang` and length-shift maps.
3. **Clocked Arithmetic Programs and `TimeConstructible` (`Section 3`):**
   - Concrete countable clock-program syntax `ClockProg` with bijective Gödel encoding
     `encodeClockProg`/`decodeClockProg`, exact output `clockVal`, honest unary step cost
     `clockCost`, and fuel-checked evaluator `evalClockFuel`.
   - Defines `TimeConstructible t` and constructs concrete witnesses for linear (`n + 1`),
     polynomial (`(n + 2)^k`), quasilinear (`(n + 2) * (log₂(n + 2) + 1)`), iterated-root
     (`(n + 2) * (iterSqrt d (n + 2) + 1)`), linear-exponential (`2^(c * n)` and `2^(n + 1)`),
     polynomial-exponential (`2^((n + 2)^k)`), and compositions of time-constructible bounds.
4. **Sparse Diagonalization Band Schedule (`Section 4`):**
   - Defines `bandStart`, `bandEnd`, `bandBudget`, and `bandStartFor`/`bandEndFor`, together
     with the clocked linear-time band locator `findBandClocked`.
   - Proves exact geometric growth (`bandEndSum cp k < 2 * bandStart cp k`), exact agreement
     with the mathematical band specification (`findBandClocked_spec`), and strict linear
     step cost (`stepsUsed ≤ (3 * c_clk + 5) * n + 2`) without assuming monotonicity of `t₂`.
5. **Concrete Clocked Nondeterministic Word Programs (`NTProg`) and Complexity Classes (`Section 5`):**
   - Defines `NTProg` (including `dfaProg`, `branchWitness`, `detOnly`, `patchFinite`,
     `shiftSucc`, `shiftPred`, `padExec`, `unpadExec`, `univSim`, `detComplement`, and
     `sfmDiag`), bijective Gödel coding `encodeProg`/`decodeProg`, and step-counted semantics
     `evalNT` with `evalNT_steps_le` and `evalNT_mono`.
   - Defines `StepCount`, `AcceptsWithIn`, `AcceptsIn`, `Accepts`, `UnambiguousNTProg`,
     `InDTIME`, `InNTIME`, `InCoNTIME`, `InUP`, `InP`, `InNP`, `InCoNP`, `InUPPoly`, `InE`,
     `InNE`, `InEXP`, `InNEXP`, proves `DTIME ⊆ UP ⊆ NTIME`, `NTIME(t) ⊆ DTIME(2^{O(t)})`,
     `co-NTIME(t) ⊆ DTIME(2^{O(t)})`, and proves `sfmDiagLang cp c_clk ∈ InNTIME t₂`.
-/

set_option autoImplicit false

namespace PNP.SFM78

/-! ## Section 1: Binary Words, Unary Strings, Pairing, and Witness Enumeration -/

/-- Binary words over `{false, true}` (definitionally `List Bool`). -/
abbrev Word := List Bool

/-- A Boolean language over binary words. -/
abbrev Language := Word → Bool

/-- Unary string `1^n` of length `n`. -/
def unary (n : ℕ) : Word := List.replicate n true

/-- Exact length of `unary n`. -/
@[simp] theorem unary_length (n : ℕ) : (unary n).length = n := List.length_replicate

/-- Executable predicate testing whether every symbol of `w` is `true`. -/
def isUnaryWord (w : Word) : Bool := w.all id

/-- `isUnaryWord w = true` holds iff every bit of `w` is `true`. -/
theorem isUnaryWord_eq_true_iff (w : Word) : isUnaryWord w = true ↔ ∀ b ∈ w, b = true := by
  simp [isUnaryWord]

/-- Every unary string `unary n` passes `isUnaryWord`. -/
@[simp] theorem isUnaryWord_unary (n : ℕ) : isUnaryWord (unary n) = true := by
  rw [isUnaryWord_eq_true_iff]
  intro b hb
  exact List.eq_of_mem_replicate hb

/-- Every word satisfying `isUnaryWord w = true` equals `unary w.length`. -/
theorem eq_unary_of_isUnaryWord {w : Word} (h : isUnaryWord w = true) : w = unary w.length := by
  have hall := (isUnaryWord_eq_true_iff w).mp h
  induction w with
  | nil => rfl
  | cons b bs ih =>
    have hb : b = true := hall b (List.mem_cons_self ..)
    have hbs : ∀ c ∈ bs, c = true := fun c hc => hall c (List.mem_cons_of_mem _ hc)
    subst hb
    simp only [unary, List.length_cons, List.replicate_succ]
    congr 1
    exact ih (by rw [isUnaryWord_eq_true_iff]; exact hbs) hbs

/-- Bit-interleaving bijective pairing of two natural numbers. -/
def mixNat (a b : ℕ) : ℕ :=
  if a = 0 ∧ b = 0 then 0
  else (a % 2) + 2 * (b % 2) + 4 * mixNat (a / 2) (b / 2)
termination_by a + b

/-- Left projection inverse to `mixNat`. -/
def unmixFst (n : ℕ) : ℕ :=
  if n = 0 then 0 else (n % 2) + 2 * unmixFst (n / 4)
termination_by n

/-- Right projection inverse to `mixNat`. -/
def unmixSnd (n : ℕ) : ℕ :=
  if n = 0 then 0 else ((n / 2) % 2) + 2 * unmixSnd (n / 4)
termination_by n

/-- `mixNat a b = 0` iff `a = 0 ∧ b = 0`. -/
theorem mixNat_eq_zero_iff (a b : ℕ) : mixNat a b = 0 ↔ a = 0 ∧ b = 0 := by
  unfold mixNat
  split
  · rename_i h; simp [h]
  · rename_i h
    constructor
    · intro hz
      have hm0 : mixNat (a / 2) (b / 2) = 0 := by omega
      have ih := (mixNat_eq_zero_iff (a / 2) (b / 2)).mp hm0
      omega
    · intro hab; exact absurd hab h
termination_by a + b

/-- Round-trip law `unmixFst (mixNat a b) = a`. -/
@[simp] theorem unmixFst_mixNat (a b : ℕ) : unmixFst (mixNat a b) = a := by
  unfold mixNat
  split
  · rename_i h; rcases h with ⟨rfl, rfl⟩; simp [unmixFst]
  · rename_i h
    have hpos : (a % 2) + 2 * (b % 2) + 4 * mixNat (a / 2) (b / 2) ≠ 0 := by
      intro hz
      have hm0 : mixNat (a / 2) (b / 2) = 0 := by omega
      have hsub := (mixNat_eq_zero_iff (a / 2) (b / 2)).mp hm0
      omega
    conv => lhs; unfold unmixFst
    simp only [hpos, ↓reduceIte]
    have hmod : ((a % 2) + 2 * (b % 2) + 4 * mixNat (a / 2) (b / 2)) % 2 = a % 2 := by omega
    have hdiv : ((a % 2) + 2 * (b % 2) + 4 * mixNat (a / 2) (b / 2)) / 4 = mixNat (a / 2) (b / 2) := by
      omega
    rw [hmod, hdiv, unmixFst_mixNat (a / 2) (b / 2)]
    omega
termination_by a + b

/-- Round-trip law `unmixSnd (mixNat a b) = b`. -/
@[simp] theorem unmixSnd_mixNat (a b : ℕ) : unmixSnd (mixNat a b) = b := by
  unfold mixNat
  split
  · rename_i h; rcases h with ⟨rfl, rfl⟩; simp [unmixSnd]
  · rename_i h
    have hpos : (a % 2) + 2 * (b % 2) + 4 * mixNat (a / 2) (b / 2) ≠ 0 := by
      intro hz
      have hm0 : mixNat (a / 2) (b / 2) = 0 := by omega
      have hsub := (mixNat_eq_zero_iff (a / 2) (b / 2)).mp hm0
      omega
    conv => lhs; unfold unmixSnd
    simp only [hpos, ↓reduceIte]
    have hmod : (((a % 2) + 2 * (b % 2) + 4 * mixNat (a / 2) (b / 2)) / 2) % 2 = b % 2 := by omega
    have hdiv : ((a % 2) + 2 * (b % 2) + 4 * mixNat (a / 2) (b / 2)) / 4 = mixNat (a / 2) (b / 2) := by
      omega
    rw [hmod, hdiv, unmixSnd_mixNat (a / 2) (b / 2)]
    omega
termination_by a + b

/-- Size bound `unmixFst n ≤ n`. -/
theorem unmixFst_le (n : ℕ) : unmixFst n ≤ n := by
  unfold unmixFst
  split
  · omega
  · have ih := unmixFst_le (n / 4)
    omega
termination_by n

/-- Size bound `unmixSnd n ≤ n`. -/
theorem unmixSnd_le (n : ℕ) : unmixSnd n ≤ n := by
  unfold unmixSnd
  split
  · omega
  · have ih := unmixSnd_le (n / 4)
    omega
termination_by n

/-- Monotonic lower bound `a ≤ mixNat a b`. -/
theorem le_mixNat_left (a b : ℕ) : a ≤ mixNat a b := by
  have h := unmixFst_le (mixNat a b)
  simpa [unmixFst_mixNat] using h

/-- Monotonic lower bound `b ≤ mixNat a b`. -/
theorem le_mixNat_right (a b : ℕ) : b ≤ mixNat a b := by
  have h := unmixSnd_le (mixNat a b)
  simpa [unmixSnd_mixNat] using h

/-- Self-delimiting unary prefix `1^n 0` of length `n + 1`. -/
def unaryPrefix (n : ℕ) : Word := List.replicate n true ++ [false]

/-- Exact length of `unaryPrefix n`. -/
@[simp] theorem unaryPrefix_length (n : ℕ) : (unaryPrefix n).length = n + 1 := by
  simp [unaryPrefix]

/-- Parse a leading self-delimiting unary prefix `1^n 0`. -/
def parseUnaryPrefix : Word → Option (ℕ × Word)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (parseUnaryPrefix rest).map fun p => (p.1 + 1, p.2)

/-- Round-trip law for `parseUnaryPrefix`. -/
@[simp] theorem parseUnaryPrefix_append (n : ℕ) (rest : Word) :
    parseUnaryPrefix (unaryPrefix n ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [unaryPrefix, List.replicate_succ, List.cons_append, parseUnaryPrefix] at ih ⊢
    rw [ih]; rfl

/-- Soundness of `parseUnaryPrefix`: parsed words decompose as `unaryPrefix n ++ rest`. -/
theorem parseUnaryPrefix_sound : ∀ (w : Word) (n : ℕ) (rest : Word),
    parseUnaryPrefix w = some (n, rest) → w = unaryPrefix n ++ rest
  | [], _, _, h => by cases h
  | false :: rs, n, rest, h => by
    simp only [parseUnaryPrefix, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | true :: rs, n, rest, h => by
    simp only [parseUnaryPrefix] at h
    cases hp : parseUnaryPrefix rs with
    | none => simp [hp] at h
    | some p =>
      simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have ih := parseUnaryPrefix_sound rs p.1 p.2 hp
      simp [unaryPrefix, List.replicate_succ, ih]

/-- Self-delimiting pairing of a machine code `e` and input word `x`: `1^e 0 ++ x`. -/
def pairNatWord (e : ℕ) (x : Word) : Word := unaryPrefix e ++ x

/-- Inverse parser for `pairNatWord`. -/
def unpairNatWord (z : Word) : Option (ℕ × Word) := parseUnaryPrefix z

/-- Exact length of `pairNatWord e x`. -/
@[simp] theorem pairNatWord_length (e : ℕ) (x : Word) :
    (pairNatWord e x).length = e + 1 + x.length := by
  simp [pairNatWord, Nat.add_assoc]

/-- Round-trip law `unpairNatWord (pairNatWord e x) = some (e, x)`. -/
@[simp] theorem unpairNatWord_pairNatWord (e : ℕ) (x : Word) :
    unpairNatWord (pairNatWord e x) = some (e, x) :=
  parseUnaryPrefix_append e x

/-- Soundness of `unpairNatWord`: `e + 1 + u.length = z.length`. -/
theorem unpairNatWord_length {z u : Word} {e : ℕ} (h : unpairNatWord z = some (e, u)) :
    e + 1 + u.length = z.length := by
  have hs := parseUnaryPrefix_sound z e u h
  subst hs
  simp [Nat.add_assoc]

/-- Complete list of all binary words of exact length `k`. -/
def wordsOfLen : ℕ → List Word
  | 0 => [[]]
  | k + 1 =>
    let prev := wordsOfLen k
    prev.map (false :: ·) ++ prev.map (true :: ·)

/-- Exact cardinality `|(wordsOfLen k)| = 2 ^ k`. -/
@[simp] theorem wordsOfLen_length (k : ℕ) : (wordsOfLen k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [wordsOfLen, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

/-- Membership characterization for `wordsOfLen`. -/
theorem mem_wordsOfLen_iff (k : ℕ) (w : Word) : w ∈ wordsOfLen k ↔ w.length = k := by
  induction k generalizing w with
  | zero =>
    cases w <;> simp [wordsOfLen]
  | succ m ih =>
    cases w with
    | nil => simp [wordsOfLen]
    | cons b bs =>
      cases b <;> simp [wordsOfLen, ih]

/-- Complete list of all binary words of length `≤ B`. -/
def wordsUpTo : ℕ → List Word
  | 0 => [[]]
  | B + 1 => wordsUpTo B ++ wordsOfLen (B + 1)

/-- Exact cardinality `(wordsUpTo B).length + 1 = 2 ^ (B + 1)`. -/
theorem wordsUpTo_length_succ (B : ℕ) : (wordsUpTo B).length + 1 = 2 ^ (B + 1) := by
  induction B with
  | zero => rfl
  | succ m ih =>
    simp only [wordsUpTo, List.length_append, wordsOfLen_length]
    have hp : 2 ^ (m + 1 + 1) = 2 ^ (m + 1) + 2 ^ (m + 1) := by
      rw [Nat.pow_succ]; omega
    omega

/-- Strict bound `(wordsUpTo B).length < 2 ^ (B + 1)`. -/
theorem wordsUpTo_length_lt (B : ℕ) : (wordsUpTo B).length < 2 ^ (B + 1) := by
  have := wordsUpTo_length_succ B; omega

/-- Membership characterization `w ∈ wordsUpTo B ↔ w.length ≤ B`. -/
theorem mem_wordsUpTo_iff (B : ℕ) (w : Word) : w ∈ wordsUpTo B ↔ w.length ≤ B := by
  induction B with
  | zero =>
    cases w <;> simp [wordsUpTo]
  | succ m ih =>
    simp only [wordsUpTo, List.mem_append, ih, mem_wordsOfLen_iff]
    omega

/-- Bijective encoding of a binary word into `ℕ`. -/
def encodeWord : Word → ℕ
  | [] => 0
  | false :: ws => 2 * encodeWord ws + 1
  | true :: ws => 2 * encodeWord ws + 2

/-- Decoding from `ℕ` back to a binary word. -/
def decodeWord (n : ℕ) : Word :=
  if n = 0 then []
  else if n % 2 = 1 then false :: decodeWord ((n - 1) / 2)
  else true :: decodeWord ((n - 2) / 2)
termination_by n

/-- Round-trip law `decodeWord (encodeWord w) = w`. -/
@[simp] theorem decodeWord_encodeWord : ∀ w : Word, decodeWord (encodeWord w) = w
  | [] => by simp [encodeWord, decodeWord]
  | false :: ws => by
    conv => lhs; unfold encodeWord decodeWord
    simp [show (2 * encodeWord ws + 1) % 2 = 1 by omega, decodeWord_encodeWord ws]
  | true :: ws => by
    conv => lhs; unfold encodeWord decodeWord
    simp [decodeWord_encodeWord ws]

/-- Bijective encoding of a list of natural numbers into `ℕ`. -/
def encodeNatList : List ℕ → ℕ
  | [] => 0
  | a :: rs => mixNat a (encodeNatList rs) + 1

/-- Decoding from `ℕ` back to `List ℕ`. -/
def decodeNatList (n : ℕ) : List ℕ :=
  if hn : n = 0 then []
  else
    have hlt : unmixSnd (n - 1) < n := by have := unmixSnd_le (n - 1); omega
    unmixFst (n - 1) :: decodeNatList (unmixSnd (n - 1))
termination_by n

/-- Round-trip law `decodeNatList (encodeNatList xs) = xs`. -/
@[simp] theorem decodeNatList_encodeNatList : ∀ xs : List ℕ, decodeNatList (encodeNatList xs) = xs
  | [] => by simp [encodeNatList, decodeNatList]
  | a :: rs => by
    conv => lhs; unfold encodeNatList decodeNatList
    let m := mixNat a (encodeNatList rs)
    simp only [show m + 1 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel, m,
      unmixFst_mixNat, unmixSnd_mixNat, decodeNatList_encodeNatList rs]

/-- Bijective encoding of a finite `(Word × Bool)` lookup table into `ℕ`. -/
def encodeTable : List (Word × Bool) → ℕ
  | [] => 0
  | (w, b) :: rest => mixNat (2 * encodeWord w + if b then 1 else 0) (encodeTable rest) + 1

/-- Decoding from `ℕ` back to a finite lookup table. -/
def decodeTable (n : ℕ) : List (Word × Bool) :=
  if hn : n = 0 then []
  else
    let head := unmixFst (n - 1)
    let tail := unmixSnd (n - 1)
    have hlt : tail < n := by have := unmixSnd_le (n - 1); omega
    (decodeWord (head / 2), head % 2 == 1) :: decodeTable tail
termination_by n

/-- Round-trip law `decodeTable (encodeTable tbl) = tbl`. -/
@[simp] theorem decodeTable_encodeTable :
    ∀ tbl : List (Word × Bool), decodeTable (encodeTable tbl) = tbl
  | [] => by simp [encodeTable, decodeTable]
  | (w, b) :: rest => by
    conv => lhs; unfold encodeTable decodeTable
    let m := mixNat (2 * encodeWord w + if b then 1 else 0) (encodeTable rest)
    simp only [show m + 1 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel, m,
      unmixFst_mixNat, unmixSnd_mixNat, decodeTable_encodeTable rest]
    cases b
    · simp
    · simp [show (2 * encodeWord w + 1) / 2 = encodeWord w by omega,
        show (2 * encodeWord w + 1) % 2 = 1 by omega]

/-- Look up a word in a finite `(Word × Bool)` table, defaulting to `false`. -/
def lookupTable (tbl : List (Word × Bool)) (x : Word) : Bool :=
  match tbl.find? (fun p => p.1 == x) with
  | some (_, b) => b
  | none => false

/-- Finite table recording `L` on all binary words of length `< N0`. -/
def finitePatchTable (L : Language) : ℕ → List (Word × Bool)
  | 0 => []
  | k + 1 => (wordsUpTo k).map (fun x => (x, L x))

/-- Soundness of `finitePatchTable`: exact lookup on every word of length `< N0`. -/
theorem lookupTable_finitePatchTable (L : Language) (N0 : ℕ) {x : Word} (hx : x.length < N0) :
    lookupTable (finitePatchTable L N0) x = L x := by
  cases N0 with
  | zero => omega
  | succ k =>
    unfold lookupTable finitePatchTable
    have hmem : (x, L x) ∈ (wordsUpTo k).map (fun y => (y, L y)) :=
      List.mem_map.mpr ⟨x, (mem_wordsUpTo_iff k x).mpr (by omega), rfl⟩
    cases hf : ((wordsUpTo k).map (fun y => (y, L y))).find? (fun p => p.1 == x) with
    | none =>
      have := List.find?_eq_none.mp hf (x, L x) hmem
      simp at this
    | some p =>
      have hp_mem := List.mem_of_find?_eq_some hf
      have hp_pred := List.find?_some hf
      simp only [beq_iff_eq] at hp_pred
      rcases List.mem_map.mp hp_mem with ⟨y, _, hy⟩
      subst hy
      exact congrArg L hp_pred

/-! ## Section 2: Alphabet-Padding and Translational Length-Shift Combinators -/

/-- Exact-length right-delimited alphabet padding: appends a delimiter `false` followed by
`targetLen - |x| - 1` padding symbols `true`, yielding exact length `targetLen` whenever
`|x| + 1 ≤ targetLen`. -/
def padWord (targetLen : ℕ) (x : Word) : Word :=
  x ++ false :: List.replicate (targetLen - x.length - 1) true

/-- Exact length of `padWord targetLen x` when `x.length + 1 ≤ targetLen`. -/
theorem padWord_length {targetLen : ℕ} {x : Word} (h : x.length + 1 ≤ targetLen) :
    (padWord targetLen x).length = targetLen := by
  simp only [padWord, List.length_append, List.length_cons, List.length_replicate]
  omega

/-- Strip leading `true` bits followed by a single `false` delimiter from a reversed word. -/
def stripLeadingTrueThenFalse : Word → Option Word
  | [] => none
  | false :: rest => some rest
  | true :: rest => stripLeadingTrueThenFalse rest

/-- Strip trailing `true` padding symbols and the final `false` delimiter from `y`. -/
def stripPad (y : Word) : Option Word :=
  (stripLeadingTrueThenFalse y.reverse).map List.reverse

/-- Helper: stripping `List.replicate k true ++ false :: rest` returns `some rest`. -/
theorem stripLeadingTrueThenFalse_replicate (k : ℕ) (rest : Word) :
    stripLeadingTrueThenFalse (List.replicate k true ++ false :: rest) = some rest := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simpa [List.replicate_succ, stripLeadingTrueThenFalse] using ih

/-- Helper soundness: if `stripLeadingTrueThenFalse r = some u`, then `u.length + 1 ≤ r.length`
and `r = List.replicate k true ++ false :: u` for some `k`. -/
theorem stripLeadingTrueThenFalse_sound : ∀ (r u : Word),
    stripLeadingTrueThenFalse r = some u →
      ∃ k : ℕ, r = List.replicate k true ++ false :: u
  | [], _, h => by cases h
  | false :: rs, u, h => by
    simp only [stripLeadingTrueThenFalse, Option.some.injEq] at h
    subst h
    exact ⟨0, rfl⟩
  | true :: rs, u, h => by
    obtain ⟨k, hk⟩ := stripLeadingTrueThenFalse_sound rs u h
    exact ⟨k + 1, by simp [List.replicate_succ, hk]⟩

/-- Round-trip law: `stripPad (padWord targetLen x) = some x`. -/
@[simp] theorem stripPad_padWord (targetLen : ℕ) (x : Word) :
    stripPad (padWord targetLen x) = some x := by
  unfold stripPad padWord
  have hrev : (x ++ false :: List.replicate (targetLen - x.length - 1) true).reverse =
      List.replicate (targetLen - x.length - 1) true ++ false :: x.reverse := by
    simp [List.reverse_append, List.reverse_cons, List.reverse_replicate, List.append_assoc]
  rw [hrev, stripLeadingTrueThenFalse_replicate]
  simp

/-- Soundness of `stripPad`: recovered word `u` satisfies `u.length + 1 ≤ y.length` and
`y = padWord y.length u`. -/
theorem stripPad_sound {y u : Word} (h : stripPad y = some u) :
    u.length + 1 ≤ y.length ∧ y = padWord y.length u := by
  unfold stripPad at h
  cases hs : stripLeadingTrueThenFalse y.reverse with
  | none => simp [hs] at h
  | some r =>
    simp only [hs, Option.map_some, Option.some.injEq] at h
    subst h
    obtain ⟨k, hk⟩ := stripLeadingTrueThenFalse_sound y.reverse r hs
    have hy : y = r.reverse ++ false :: List.replicate k true := by
      have hrr := congrArg List.reverse hk
      simp only [List.reverse_reverse, List.reverse_append, List.reverse_cons,
        List.reverse_replicate, List.append_assoc] at hrr
      exact hrr
    have hlen : y.length = r.reverse.length + 1 + k := by
      rw [hy]
      simp only [List.length_append, List.length_cons, List.length_replicate]
      omega
    refine ⟨by omega, ?_⟩
    unfold padWord
    have hk_eq : y.length - r.reverse.length - 1 = k := by omega
    rw [hk_eq]
    exact hy

/-- Parse a word padded according to length function `padLen : ℕ → ℕ`. -/
def unpadWord (padLen : ℕ → ℕ) (y : Word) : Option Word :=
  match stripPad y with
  | none => none
  | some u => if padLen u.length == y.length then some u else none

/-- Round-trip law for `unpadWord` when `x.length + 1 ≤ padLen x.length`. -/
theorem unpadWord_padWord {padLen : ℕ → ℕ} {x : Word} (h : x.length + 1 ≤ padLen x.length) :
    unpadWord padLen (padWord (padLen x.length) x) = some x := by
  unfold unpadWord
  rw [stripPad_padWord, padWord_length h]
  simp

/-- Soundness of `unpadWord`: any parsed word satisfies `y.length = padLen u.length` and
`y = padWord (padLen u.length) u`. -/
theorem unpadWord_sound {padLen : ℕ → ℕ} {y u : Word} (h : unpadWord padLen y = some u) :
    u.length + 1 ≤ y.length ∧ y.length = padLen u.length ∧ y = padWord (padLen u.length) u := by
  unfold unpadWord at h
  cases hs : stripPad y with
  | none => simp [hs] at h
  | some u' =>
    simp only [hs] at h
    by_cases heq : (padLen u'.length == y.length) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hlen : padLen u'.length = y.length := beq_iff_eq.mp heq
      obtain ⟨hle, hy⟩ := stripPad_sound hs
      exact ⟨hle, hlen.symm, by rwa [hlen]⟩
    · simp [heq] at h

/-- Padded version of language `L` under padding length function `padLen`. -/
def padLang (padLen : ℕ → ℕ) (L : Language) (y : Word) : Bool :=
  match unpadWord padLen y with
  | some u => L u
  | none => false

/-- Exact membership equivalence for `padLang` on padded words. -/
theorem padLang_padWord {padLen : ℕ → ℕ} {L : Language} {x : Word}
    (h : x.length + 1 ≤ padLen x.length) :
    padLang padLen L (padWord (padLen x.length) x) = L x := by
  unfold padLang
  rw [unpadWord_padWord h]

/-- Length-shift up by one symbol: prepends `true` to `x`. -/
def shiftUpWord (x : Word) : Word := true :: x

/-- Length-shift down by one symbol: strips a leading `true`. -/
def shiftDownWord : Word → Option Word
  | true :: rest => some rest
  | _ => none

/-- Round-trip law for `shiftDownWord (shiftUpWord x)`. -/
@[simp] theorem shiftDownWord_shiftUpWord (x : Word) : shiftDownWord (shiftUpWord x) = some x := rfl

/-! ## Section 3: Clocked Arithmetic Programs (`ClockProg`) and `TimeConstructible` -/

/-- Iterated integer square root `iterSqrt d m` (`d`-fold `Nat.sqrt`), modeling fractional
exponent growth `m ^ (2^(-d))`. -/
def iterSqrt : ℕ → ℕ → ℕ
  | 0, m => m
  | d + 1, m => Nat.sqrt (iterSqrt d m)

/-- `iterSqrt d m ≤ m` for every `d` and `m`. -/
theorem iterSqrt_le (d m : ℕ) : iterSqrt d m ≤ m := by
  induction d with
  | zero => exact Nat.le_refl m
  | succ k ih =>
    exact Nat.le_trans (Nat.sqrt_le_self _) ih

/-- Exact inverse witness: `iterSqrt d (m ^ (2 ^ d)) = m`. -/
theorem iterSqrt_pow_two_pow (d m : ℕ) : iterSqrt d (m ^ (2 ^ d)) = m := by
  induction d generalizing m with
  | zero => simp [iterSqrt]
  | succ k ih =>
    simp only [iterSqrt]
    have hexp : m ^ (2 ^ (k + 1)) = (m ^ 2) ^ (2 ^ k) := by
      rw [← Nat.pow_mul, Nat.pow_succ']
    rw [hexp, ih (m ^ 2)]
    rw [Nat.pow_two, Nat.sqrt_eq]

/-- Monotonicity of `iterSqrt d` in its argument. -/
theorem iterSqrt_mono (d : ℕ) {a b : ℕ} (h : a ≤ b) : iterSqrt d a ≤ iterSqrt d b := by
  induction d with
  | zero => exact h
  | succ k ih => exact Nat.sqrt_le_sqrt ih

/-- Concrete countable clock-program syntax for deterministic step-counted time bounds. -/
inductive ClockProg where
  -- Returns input length `n` (cost `n + 1`).
  | inputLen
  -- Returns constant `k` (cost `k + 1`).
  | const (k : ℕ)
  -- Sum of two sub-clocks.
  | add (a b : ClockProg)
  -- Product of two sub-clocks.
  | mul (a b : ClockProg)
  -- Constant-exponent power `a(n)^k`.
  | pow (a : ClockProg) (k : ℕ)
  -- Base-2 exponential `2^(a(n))`.
  | exp2 (a : ClockProg)
  -- Binary logarithm `Nat.log 2 (a(n))`.
  | log2 (a : ClockProg)
  -- Integer square root `Nat.sqrt (a(n))`.
  | sqrt (a : ClockProg)
  -- Composition `f(g(n))`.
  | comp (f g : ClockProg)
  deriving DecidableEq, Repr

/-- Exact mathematical value computed by a `ClockProg` at input length `n`. -/
def clockVal : ClockProg → ℕ → ℕ
  | .inputLen, n => n
  | .const k, _ => k
  | .add a b, n => clockVal a n + clockVal b n
  | .mul a b, n => clockVal a n * clockVal b n
  | .pow a k, n => (clockVal a n) ^ k
  | .exp2 a, n => 2 ^ (clockVal a n)
  | .log2 a, n => Nat.log 2 (clockVal a n)
  | .sqrt a, n => Nat.sqrt (clockVal a n)
  | .comp f g, n => clockVal f (clockVal g n)

/-- Honest unary step cost expended by evaluating a `ClockProg` at input length `n`. -/
def clockCost : ClockProg → ℕ → ℕ
  | .inputLen, n => n + 1
  | .const k, _ => k + 1
  | .add a b, n => clockCost a n + clockCost b n + 1
  | .mul a b, n => clockCost a n + clockCost b n + clockVal a n * clockVal b n + 1
  | .pow a k, n => clockCost a n + (clockVal a n) ^ k + k + 1
  | .exp2 a, n => clockCost a n + 2 ^ (clockVal a n) + 1
  | .log2 a, n => clockCost a n + Nat.log 2 (clockVal a n) + 1
  | .sqrt a, n => clockCost a n + Nat.sqrt (clockVal a n) + 1
  | .comp f g, n => clockCost g n + clockCost f (clockVal g n) + 1

/-- Every `ClockProg` expends at least `1` step on every input length. -/
theorem clockCost_pos (cp : ClockProg) (n : ℕ) : 1 ≤ clockCost cp n := by
  cases cp <;> exact Nat.succ_le_succ (Nat.zero_le _)

/-- Fuel-checked deterministic evaluator for `ClockProg`. -/
def evalClockFuel (cp : ClockProg) (n fuel : ℕ) : Option ℕ :=
  if clockCost cp n ≤ fuel then some (clockVal cp n) else none

/-- Fuel monotonicity for `evalClockFuel`. -/
theorem evalClockFuel_mono {cp : ClockProg} {n f1 f2 v : ℕ}
    (hle : f1 ≤ f2) (heval : evalClockFuel cp n f1 = some v) :
    evalClockFuel cp n f2 = some v := by
  unfold evalClockFuel at heval ⊢
  split at heval
  · rename_i hc
    have hc2 : clockCost cp n ≤ f2 := Nat.le_trans hc hle
    simp only [hc2, ↓reduceIte]
    exact heval
  · cases heval

/-- Bijective Gödel encoding of `ClockProg` into `ℕ`. -/
def encodeClockProg : ClockProg → ℕ
  | .inputLen => 0
  | .const k => 9 * k + 1
  | .add a b => 9 * (mixNat (encodeClockProg a) (encodeClockProg b) + 1) + 2
  | .mul a b => 9 * (mixNat (encodeClockProg a) (encodeClockProg b) + 1) + 3
  | .pow a k => 9 * (mixNat (encodeClockProg a) k + 1) + 4
  | .exp2 a => 9 * (encodeClockProg a + 1) + 5
  | .log2 a => 9 * (encodeClockProg a + 1) + 6
  | .sqrt a => 9 * (encodeClockProg a + 1) + 7
  | .comp f g => 9 * (mixNat (encodeClockProg f) (encodeClockProg g) + 1) + 8

/-- Total decoding from `ℕ` back to `ClockProg`. -/
def decodeClockProg (n : ℕ) : ClockProg :=
  if n = 0 then .inputLen
  else
    let q := n / 9
    match n % 9 with
    | 1 => .const q
    | 2 => if hq : q = 0 then .inputLen else
        have : unmixFst (q - 1) < n := by have := unmixFst_le (q - 1); omega
        have : unmixSnd (q - 1) < n := by have := unmixSnd_le (q - 1); omega
        .add (decodeClockProg (unmixFst (q - 1))) (decodeClockProg (unmixSnd (q - 1)))
    | 3 => if hq : q = 0 then .inputLen else
        have : unmixFst (q - 1) < n := by have := unmixFst_le (q - 1); omega
        have : unmixSnd (q - 1) < n := by have := unmixSnd_le (q - 1); omega
        .mul (decodeClockProg (unmixFst (q - 1))) (decodeClockProg (unmixSnd (q - 1)))
    | 4 => if hq : q = 0 then .inputLen else
        have : unmixFst (q - 1) < n := by have := unmixFst_le (q - 1); omega
        .pow (decodeClockProg (unmixFst (q - 1))) (unmixSnd (q - 1))
    | 5 => if hq : q = 0 then .inputLen else
        have : q - 1 < n := by omega
        .exp2 (decodeClockProg (q - 1))
    | 6 => if hq : q = 0 then .inputLen else
        have : q - 1 < n := by omega
        .log2 (decodeClockProg (q - 1))
    | 7 => if hq : q = 0 then .inputLen else
        have : q - 1 < n := by omega
        .sqrt (decodeClockProg (q - 1))
    | 8 => if hq : q = 0 then .inputLen else
        have : unmixFst (q - 1) < n := by have := unmixFst_le (q - 1); omega
        have : unmixSnd (q - 1) < n := by have := unmixSnd_le (q - 1); omega
        .comp (decodeClockProg (unmixFst (q - 1))) (decodeClockProg (unmixSnd (q - 1)))
    | _ => .inputLen
termination_by n

/-- Round-trip law `decodeClockProg (encodeClockProg cp) = cp`. -/
@[simp] theorem decodeClockProg_encodeClockProg :
    ∀ cp : ClockProg, decodeClockProg (encodeClockProg cp) = cp
  | .inputLen => by simp [encodeClockProg, decodeClockProg]
  | .const k => by
    conv => lhs; unfold encodeClockProg decodeClockProg
    simp [show (9 * k + 1) / 9 = k by omega, show (9 * k + 1) % 9 = 1 by omega]
  | .add a b => by
    conv => lhs; unfold encodeClockProg decodeClockProg
    let m := mixNat (encodeClockProg a) (encodeClockProg b)
    simp only [show 9 * (m + 1) + 2 ≠ 0 by omega, ↓reduceIte,
      show (9 * (m + 1) + 2) / 9 = m + 1 by omega, show (9 * (m + 1) + 2) % 9 = 2 by omega,
      show m + 1 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel, m, unmixFst_mixNat, unmixSnd_mixNat,
      decodeClockProg_encodeClockProg a, decodeClockProg_encodeClockProg b]
  | .mul a b => by
    conv => lhs; unfold encodeClockProg decodeClockProg
    let m := mixNat (encodeClockProg a) (encodeClockProg b)
    simp only [show 9 * (m + 1) + 3 ≠ 0 by omega, ↓reduceIte,
      show (9 * (m + 1) + 3) / 9 = m + 1 by omega, show (9 * (m + 1) + 3) % 9 = 3 by omega,
      show m + 1 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel, m, unmixFst_mixNat, unmixSnd_mixNat,
      decodeClockProg_encodeClockProg a, decodeClockProg_encodeClockProg b]
  | .pow a k => by
    conv => lhs; unfold encodeClockProg decodeClockProg
    let m := mixNat (encodeClockProg a) k
    simp only [show 9 * (m + 1) + 4 ≠ 0 by omega, ↓reduceIte,
      show (9 * (m + 1) + 4) / 9 = m + 1 by omega, show (9 * (m + 1) + 4) % 9 = 4 by omega,
      show m + 1 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel, m, unmixFst_mixNat, unmixSnd_mixNat,
      decodeClockProg_encodeClockProg a]
  | .exp2 a => by
    conv => lhs; unfold encodeClockProg decodeClockProg
    let m := encodeClockProg a
    simp only [show 9 * (m + 1) + 5 ≠ 0 by omega, ↓reduceIte,
      show (9 * (m + 1) + 5) / 9 = m + 1 by omega, show (9 * (m + 1) + 5) % 9 = 5 by omega,
      show m + 1 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel, m,
      decodeClockProg_encodeClockProg a]
  | .log2 a => by
    conv => lhs; unfold encodeClockProg decodeClockProg
    let m := encodeClockProg a
    simp only [show 9 * (m + 1) + 6 ≠ 0 by omega, ↓reduceIte,
      show (9 * (m + 1) + 6) / 9 = m + 1 by omega, show (9 * (m + 1) + 6) % 9 = 6 by omega,
      show m + 1 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel, m,
      decodeClockProg_encodeClockProg a]
  | .sqrt a => by
    conv => lhs; unfold encodeClockProg decodeClockProg
    let m := encodeClockProg a
    simp only [show 9 * (m + 1) + 7 ≠ 0 by omega, ↓reduceIte,
      show (9 * (m + 1) + 7) / 9 = m + 1 by omega, show (9 * (m + 1) + 7) % 9 = 7 by omega,
      show m + 1 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel, m,
      decodeClockProg_encodeClockProg a]
  | .comp f g => by
    conv => lhs; unfold encodeClockProg decodeClockProg
    let m := mixNat (encodeClockProg f) (encodeClockProg g)
    simp only [show 9 * (m + 1) + 8 ≠ 0 by omega, ↓reduceIte,
      show (9 * (m + 1) + 8) / 9 = m + 1 by omega, show (9 * (m + 1) + 8) % 9 = 8 by omega,
      show m + 1 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel, m, unmixFst_mixNat, unmixSnd_mixNat,
      decodeClockProg_encodeClockProg f, decodeClockProg_encodeClockProg g]

/-- Witness predicate that `cp` validly clocks function `t` with linear overhead factor `c_clk`. -/
def ValidClock (cp : ClockProg) (c_clk : ℕ) (t : ℕ → ℕ) : Prop :=
  0 < c_clk ∧
  (∀ n, n + 1 ≤ t n) ∧
  (∀ n, clockVal cp n = t n) ∧
  (∀ n, clockCost cp n ≤ c_clk * t n)

/-- A bounding function `t : ℕ → ℕ` is time-constructible iff some concrete `ClockProg`
computes `t(n) ≥ n + 1` in `≤ c_clk * t(n)` honest steps. -/
def TimeConstructible (t : ℕ → ℕ) : Prop :=
  ∃ (cp : ClockProg) (c_clk : ℕ), ValidClock cp c_clk t

/-- Every valid clock satisfies `evalClockFuel cp n (c_clk * t n) = some (t n)`. -/
theorem validClock_eval {cp : ClockProg} {c_clk : ℕ} {t : ℕ → ℕ}
    (h : ValidClock cp c_clk t) (n : ℕ) :
    evalClockFuel cp n (c_clk * t n) = some (t n) := by
  unfold evalClockFuel
  rw [h.2.2.1 n]
  have hc := h.2.2.2 n
  simp [hc]

/-- Linear bound `n + 1` is time-constructible. -/
theorem timeConstructible_linear : TimeConstructible (fun n => n + 1) := by
  refine ⟨.add .inputLen (.const 1), 4, by omega, fun _ => Nat.le_refl _, fun _ => rfl, ?_⟩
  intro n
  simp [clockCost]
  omega

/-- Shifted linear bound `n + 2` is time-constructible. -/
theorem timeConstructible_linear_plus2 : TimeConstructible (fun n => n + 2) := by
  refine ⟨.add .inputLen (.const 2), 4, by omega, fun n => by dsimp only; omega, fun _ => rfl, ?_⟩
  intro n
  simp only [clockCost]
  omega

/-- Helper: `n + 2 ≤ (n + 2) ^ k` whenever `1 ≤ k`. -/
theorem add_two_le_pow (n : ℕ) {k : ℕ} (hk : 1 ≤ k) : n + 2 ≤ (n + 2) ^ k := by
  calc
    n + 2 = (n + 2) ^ 1 := (Nat.pow_one _).symm
    _ ≤ (n + 2) ^ k := Nat.pow_le_pow_right (by omega) hk

/-- Helper: `k ≤ (n + 2) ^ k` for every `n` and `k`. -/
theorem le_add_two_pow (n k : ℕ) : k ≤ (n + 2) ^ k :=
  Nat.le_of_lt <|
    calc
      k < 2 ^ k := Nat.lt_two_pow_self
      _ ≤ (n + 2) ^ k := Nat.pow_le_pow_left (by omega) k

/-- Every polynomial bound `(n + 2)^k` (`k ≥ 1`) is time-constructible. -/
theorem timeConstructible_poly {k : ℕ} (hk : 1 ≤ k) :
    TimeConstructible (fun n => (n + 2) ^ k) := by
  refine ⟨.pow (.add .inputLen (.const 2)) k, 8, by omega, ?_, fun _ => rfl, ?_⟩
  · intro n; dsimp only; have := add_two_le_pow n hk; omega
  · intro n
    simp only [clockCost, clockVal]
    have h1 : n + 2 ≤ (n + 2) ^ k := add_two_le_pow n hk
    have h2 : k ≤ (n + 2) ^ k := le_add_two_pow n k
    omega

/-- Quasilinear bound `(n + 2) * (Nat.log 2 (n + 2) + 1)` is time-constructible. -/
theorem timeConstructible_quasilinear_log :
    TimeConstructible (fun n => (n + 2) * (Nat.log 2 (n + 2) + 1)) := by
  let a := ClockProg.add .inputLen (.const 2)
  let b := ClockProg.add (.log2 a) (.const 1)
  refine ⟨.mul a b, 10, by omega, ?_, fun _ => rfl, ?_⟩
  · intro n
    dsimp only
    have h1 : 1 ≤ Nat.log 2 (n + 2) + 1 := by omega
    have h2 : n + 2 ≤ (n + 2) * (Nat.log 2 (n + 2) + 1) := Nat.le_mul_of_pos_right _ h1
    omega
  · intro n
    simp only [a, b, clockCost, clockVal]
    have hlog : Nat.log 2 (n + 2) ≤ n + 2 := Nat.log_le_self 2 (n + 2)
    have hmul : n + 2 ≤ (n + 2) * (Nat.log 2 (n + 2) + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega

/-- `ClockProg` computing `iterSqrt d (clockVal a n)`. -/
def iterSqrtProg : ℕ → ClockProg → ClockProg
  | 0, a => a
  | d + 1, a => .sqrt (iterSqrtProg d a)

/-- Exact value of `iterSqrtProg`. -/
@[simp] theorem clockVal_iterSqrtProg (d : ℕ) (a : ClockProg) (n : ℕ) :
    clockVal (iterSqrtProg d a) n = iterSqrt d (clockVal a n) := by
  induction d with
  | zero => rfl
  | succ k ih => simp [iterSqrtProg, clockVal, iterSqrt, ih]

/-- Cost bound for `iterSqrtProg`. -/
theorem clockCost_iterSqrtProg_le (d : ℕ) (a : ClockProg) (n : ℕ) :
    clockCost (iterSqrtProg d a) n ≤ clockCost a n + d * (clockVal a n + 1) := by
  induction d with
  | zero => simp [iterSqrtProg]
  | succ k ih =>
    simp only [iterSqrtProg, clockCost, clockVal_iterSqrtProg]
    have hsq : Nat.sqrt (iterSqrt k (clockVal a n)) ≤ clockVal a n :=
      Nat.le_trans (Nat.sqrt_le_self _) (iterSqrt_le k (clockVal a n))
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Fractional-power superlinear bound `(n + 2) * (iterSqrt d (n + 2) + 1)` (modeling
`n ^ (1 + 2^(-d))`) is time-constructible for every `d : ℕ`. -/
theorem timeConstructible_iterSqrt (d : ℕ) :
    TimeConstructible (fun n => (n + 2) * (iterSqrt d (n + 2) + 1)) := by
  let a := ClockProg.add .inputLen (.const 2)
  let b := ClockProg.add (iterSqrtProg d a) (.const 1)
  refine ⟨.mul a b, 2 * d + 12, by omega, ?_, fun n => by simp [a, b, clockVal], ?_⟩
  · intro n
    dsimp only
    have hmul : n + 2 ≤ (n + 2) * (iterSqrt d (n + 2) + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  · intro n
    simp only [a, b, clockCost, clockVal, clockVal_iterSqrtProg]
    have hiter := clockCost_iterSqrtProg_le d (.add .inputLen (.const 2)) n
    simp only [clockCost, clockVal] at hiter
    have hmul : n + 2 ≤ (n + 2) * (iterSqrt d (n + 2) + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have h2dmul : d * (n + 2 + 1) ≤ 2 * d * ((n + 2) * (iterSqrt d (n + 2) + 1)) := by
      have h1 : n + 2 + 1 ≤ 2 * (n + 2) := by omega
      calc d * (n + 2 + 1) ≤ d * (2 * (n + 2)) := Nat.mul_le_mul_left d h1
        _ = 2 * d * (n + 2) := by rw [← Nat.mul_assoc, Nat.mul_comm d 2]
        _ ≤ 2 * d * ((n + 2) * (iterSqrt d (n + 2) + 1)) := Nat.mul_le_mul_left (2 * d) hmul
    have hexp : (2 * d + 12) * ((n + 2) * (iterSqrt d (n + 2) + 1)) =
        2 * d * ((n + 2) * (iterSqrt d (n + 2) + 1)) +
          12 * ((n + 2) * (iterSqrt d (n + 2) + 1)) :=
      Nat.add_mul (2 * d) 12 _
    omega

/-- Helper lemma: `n + 1 ≤ 2 ^ (c * n)` whenever `1 ≤ c`. -/
theorem succ_le_two_pow_mul (n : ℕ) {c : ℕ} (hc : 1 ≤ c) : n + 1 ≤ 2 ^ (c * n) := by
  have h1 : n < 2 ^ n := Nat.lt_two_pow_self
  have h2 : 2 ^ n ≤ 2 ^ (c * n) := Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left n hc)
  omega

/-- Exponential bound `2 ^ (c * n)` (`c ≥ 1`) is time-constructible. -/
theorem timeConstructible_expLinear {c : ℕ} (hc : 1 ≤ c) :
    TimeConstructible (fun n => 2 ^ (c * n)) := by
  refine ⟨.exp2 (.mul (.const c) .inputLen), 3 * c + 8, by omega,
    fun n => succ_le_two_pow_mul n hc, fun _ => rfl, ?_⟩
  intro n
  simp only [clockCost, clockVal]
  have h1 : n + 1 ≤ 2 ^ (c * n) := succ_le_two_pow_mul n hc
  have h2 : c * n < 2 ^ (c * n) := Nat.lt_two_pow_self
  have h3 : c ≤ c * 2 ^ (c * n) := Nat.le_mul_of_pos_right c (Nat.pow_pos (by omega))
  have h4 : (3 * c + 8) * 2 ^ (c * n) = 3 * (c * 2 ^ (c * n)) + 8 * 2 ^ (c * n) := by
    rw [Nat.add_mul, Nat.mul_assoc]
  omega

/-- Exponential bound `2 ^ (n + 1)` is time-constructible. -/
theorem timeConstructible_expSucc : TimeConstructible (fun n => 2 ^ (n + 1)) := by
  refine ⟨.exp2 (.add .inputLen (.const 1)), 6, by omega, ?_, fun _ => rfl, ?_⟩
  · intro n; dsimp only
    have : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
    omega
  · intro n
    simp only [clockCost, clockVal]
    have : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
    omega

/-- Exponential-of-polynomial bound `2 ^ ((n + 2) ^ k)` (`k ≥ 1`) is time-constructible. -/
theorem timeConstructible_expPoly {k : ℕ} (hk : 1 ≤ k) :
    TimeConstructible (fun n => 2 ^ ((n + 2) ^ k)) := by
  refine ⟨.exp2 (.pow (.add .inputLen (.const 2)) k), 10, by omega, ?_, fun _ => rfl, ?_⟩
  · intro n; dsimp only
    have h1 : n + 2 ≤ (n + 2) ^ k := add_two_le_pow n hk
    have h2 : (n + 2) ^ k < 2 ^ ((n + 2) ^ k) := Nat.lt_two_pow_self
    omega
  · intro n
    simp only [clockCost, clockVal]
    have h1 : n + 2 ≤ (n + 2) ^ k := add_two_le_pow n hk
    have h2 : k ≤ (n + 2) ^ k := le_add_two_pow n k
    have h3 : (n + 2) ^ k < 2 ^ ((n + 2) ^ k) := Nat.lt_two_pow_self
    omega

/-- Composition of two time-constructible bounds is time-constructible. -/
theorem timeConstructible_comp {f g : ℕ → ℕ}
    (hf : TimeConstructible f) (hg : TimeConstructible g) :
    TimeConstructible (fun n => f (g n)) := by
  rcases hf with ⟨cpf, cf, hcf, hflb, hfval, hfcost⟩
  rcases hg with ⟨cpg, cg, hcg, hglb, hgval, hgcost⟩
  refine ⟨.comp cpf cpg, cf + cg + 1, by omega, ?_, ?_, ?_⟩
  · intro n; dsimp only
    have h1 := hglb n
    have h2 := hflb (g n)
    omega
  · intro n
    simp [clockVal, hgval, hfval]
  · intro n
    simp only [clockCost, hgval]
    have h1 := hgcost n
    have h2 := hfcost (g n)
    have h3 : g n + 1 ≤ f (g n) := hflb (g n)
    have h4 : cg * g n ≤ cg * f (g n) := Nat.mul_le_mul_left cg (by omega)
    have h5 : (cf + cg + 1) * f (g n) = cf * f (g n) + cg * f (g n) + f (g n) := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega

/-! ## Section 4: Sparse Diagonalization Band Schedule and Clocked Band Locator -/

/-- Exact brute-force complementation step budget at band `k` for clock `cp`. -/
def bandBudgetFrom (cp : ClockProg) (k a : ℕ) : ℕ :=
  let e := unmixFst k
  let v := clockVal cp (a - 1)
  let S := v / (e + 1)
  2 ^ (S + 1) * ((e + 1) * (S + 1) + a + 2)

/-- Sparse endpoint `b_k` computed from band index `k` and band start `a_k`. -/
def bandEndFrom (cp : ClockProg) (k a : ℕ) : ℕ :=
  2 * a + 2 + clockVal cp (a - 1) + bandBudgetFrom cp k a

/-- Start length `a_k` of the `k`-th diagonalization band for clock `cp`. -/
def bandStart (cp : ClockProg) : ℕ → ℕ
  | 0 => 1
  | k + 1 => bandEndFrom cp k (bandStart cp k) + 1

/-- End length `b_k` of the `k`-th diagonalization band for clock `cp`. -/
def bandEnd (cp : ClockProg) (k : ℕ) : ℕ :=
  bandEndFrom cp k (bandStart cp k)

/-- Exact brute-force complementation step budget at the endpoint of band `k`. -/
def bandBudget (cp : ClockProg) (k : ℕ) : ℕ :=
  bandBudgetFrom cp k (bandStart cp k)

/-- Start length of the `r`-th band dedicated to machine code `e`. -/
def bandStartFor (cp : ClockProg) (e r : ℕ) : ℕ :=
  bandStart cp (mixNat e r)

/-- End length of the `r`-th band dedicated to machine code `e`. -/
def bandEndFor (cp : ClockProg) (e r : ℕ) : ℕ :=
  bandEnd cp (mixNat e r)

/-- Every band starts at length `≥ 1`. -/
theorem bandStart_pos (cp : ClockProg) (k : ℕ) : 1 ≤ bandStart cp k := by
  cases k with
  | zero => exact Nat.le_refl 1
  | succ m => simp only [bandStart]; omega

/-- Every band endpoint satisfies `2 * bandStart cp k + 2 ≤ bandEnd cp k`. -/
theorem two_mul_bandStart_add_two_le_bandEnd (cp : ClockProg) (k : ℕ) :
    2 * bandStart cp k + 2 ≤ bandEnd cp k := by
  simp only [bandEnd, bandEndFrom]
  omega

/-- Strict band separation: `bandStart cp k < bandEnd cp k`. -/
theorem bandStart_lt_bandEnd (cp : ClockProg) (k : ℕ) : bandStart cp k < bandEnd cp k := by
  have h1 := bandStart_pos cp k
  have h2 := two_mul_bandStart_add_two_le_bandEnd cp k
  omega

/-- Every band endpoint is at least `4`. -/
theorem four_le_bandEnd (cp : ClockProg) (k : ℕ) : 4 ≤ bandEnd cp k := by
  have h1 := bandStart_pos cp k
  have h2 := two_mul_bandStart_add_two_le_bandEnd cp k
  omega

/-- Band starts grow strictly: `k + 1 ≤ bandStart cp k`. -/
theorem succ_le_bandStart (cp : ClockProg) (k : ℕ) : k + 1 ≤ bandStart cp k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ m ih =>
    have hlt := bandStart_lt_bandEnd cp m
    change m + 2 ≤ bandEnd cp m + 1
    omega

/-- The brute-force budget fits strictly inside the endpoint length `bandEnd cp k`. -/
theorem bandBudget_lt_bandEnd (cp : ClockProg) (k : ℕ) : bandBudget cp k < bandEnd cp k := by
  have hpos := bandStart_pos cp k
  simp only [bandEnd, bandEndFrom, bandBudget]
  omega

/-- Cumulative sum of endpoints `∑_{j < k} bandEnd cp j`. -/
def bandEndSum (cp : ClockProg) : ℕ → ℕ
  | 0 => 0
  | k + 1 => bandEndSum cp k + bandEnd cp k

/-- Geometric-series bound: all earlier band endpoints sum to strictly less than
`2 * bandStart cp k`. -/
theorem bandEndSum_lt_two_mul_bandStart (cp : ClockProg) (k : ℕ) :
    bandEndSum cp k < 2 * bandStart cp k := by
  induction k with
  | zero => simp [bandEndSum, bandStart]
  | succ m ih =>
    simp only [bandEndSum]
    have h1 : 2 * bandStart cp m + 2 ≤ bandEnd cp m := two_mul_bandStart_add_two_le_bandEnd cp m
    change bandEndSum cp m + bandEnd cp m < 2 * (bandEnd cp m + 1)
    omega

/-- Bounded doubling helper testing `n < cur * 2 ^ m` without computing large powers. -/
def pow2ExceedsAux (n : ℕ) : ℕ → ℕ → Bool
  | 0, cur => decide (n < cur)
  | m + 1, cur => if n < cur then true else pow2ExceedsAux n m (2 * cur)

/-- Soundness of `pow2ExceedsAux`. -/
theorem pow2ExceedsAux_iff (n m cur : ℕ) :
    pow2ExceedsAux n m cur = true ↔ n < cur * 2 ^ m := by
  induction m generalizing cur with
  | zero => simp [pow2ExceedsAux]
  | succ k ih =>
    unfold pow2ExceedsAux
    by_cases hlt : n < cur
    · simp only [hlt, ↓reduceIte, true_iff]
      have hpos : 1 ≤ 2 ^ (k + 1) := Nat.pow_pos (by omega)
      calc n < cur := hlt
        _ = cur * 1 := (Nat.mul_one cur).symm
        _ ≤ cur * 2 ^ (k + 1) := Nat.mul_le_mul_left cur hpos
    · simp only [hlt, ↓reduceIte, ih]
      have hmul : 2 * cur * 2 ^ k = cur * 2 ^ (k + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm 2 cur, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k)]
      rw [hmul]

/-- Fast test for `n < 2 ^ m` without constructing `2 ^ m` when `2 ^ m > n`. -/
def pow2Exceeds (m n : ℕ) : Bool := pow2ExceedsAux n m 1

/-- Exact equivalence `pow2Exceeds m n = true ↔ n < 2 ^ m`. -/
theorem pow2Exceeds_iff (m n : ℕ) : pow2Exceeds m n = true ↔ n < 2 ^ m := by
  simpa [pow2Exceeds] using pow2ExceedsAux_iff n m 1

/-- Result record returned by the clocked linear-time band locator `findBandClocked`. -/
structure BandLookup where
  -- Index `k` of the unique band containing `n`.
  bandIdx : ℕ
  -- Start length `a_k = bandStart cp k`.
  bandStart : ℕ
  -- Whether `n` equals the complementation endpoint `b_k = bandEnd cp k`.
  isEnd : Bool
  -- Previous clock value `t₂(a_k - 1)` when computed without exceeding `n`.
  prevClock : ℕ
  -- Total honest computational steps expended locating the band.
  stepsUsed : ℕ
  deriving DecidableEq, Repr

/-- Clocked iterative search locating the band containing `n`, charging every clock and
arithmetic step explicitly. -/
def findBandClockedAux (cp : ClockProg) (c_clk n : ℕ) : ℕ → ℕ → ℕ → ℕ → BandLookup
  | 0, k, a, acc =>
    { bandIdx := k, bandStart := a, isEnd := false, prevClock := 0, stepsUsed := acc + 1 }
  | fuel + 1, k, a, acc =>
    let e := unmixFst k
    match evalClockFuel cp (a - 1) (c_clk * n) with
    | none =>
      { bandIdx := k, bandStart := a, isEnd := false, prevClock := 0,
        stepsUsed := acc + c_clk * n + 1 }
    | some v =>
      let cStep := clockCost cp (a - 1)
      if n < v then
        { bandIdx := k, bandStart := a, isEnd := false, prevClock := v,
          stepsUsed := acc + cStep + 1 }
      else
        let S := v / (e + 1)
        if pow2Exceeds (S + 1) n then
          { bandIdx := k, bandStart := a, isEnd := false, prevClock := v,
            stepsUsed := acc + cStep + n + 1 }
        else
          let B := 2 ^ (S + 1) * ((e + 1) * (S + 1) + a + 2)
          let b := 2 * a + 2 + v + B
          if n < b then
            { bandIdx := k, bandStart := a, isEnd := false, prevClock := v,
              stepsUsed := acc + cStep + n + 2 }
          else if n = b then
            { bandIdx := k, bandStart := a, isEnd := true, prevClock := v,
              stepsUsed := acc + cStep + n + 2 }
          else
            findBandClockedAux cp c_clk n fuel (k + 1) (b + 1) (acc + cStep + b + 2)

/-- Locate the unique SFM78 diagonalization band containing positive input length `n`. -/
def findBandClocked (cp : ClockProg) (c_clk n : ℕ) : BandLookup :=
  findBandClockedAux cp c_clk n (n + 1) 0 1 0

/-- Complete specification and linear step-cost bound for `findBandClockedAux`. -/
theorem findBandClockedAux_spec {cp : ClockProg} {c_clk : ℕ} {t : ℕ → ℕ}
    (hclk : ValidClock cp c_clk t) (n fuel k acc : ℕ)
    (hle : bandStart cp k ≤ n) (hfuel : n + 1 - bandStart cp k ≤ fuel)
    (hacc : acc ≤ (c_clk + 2) * bandEndSum cp k) :
    let res := findBandClockedAux cp c_clk n fuel k (bandStart cp k) acc
    bandStart cp res.bandIdx ≤ n ∧
    n ≤ bandEnd cp res.bandIdx ∧
    res.bandStart = bandStart cp res.bandIdx ∧
    res.isEnd = decide (n = bandEnd cp res.bandIdx) ∧
    (res.isEnd = true → res.prevClock = clockVal cp (bandStart cp res.bandIdx - 1)) ∧
    res.stepsUsed ≤ (3 * c_clk + 5) * n + 2 := by
  induction fuel generalizing k acc with
  | zero =>
    omega
  | succ f ih =>
    have hsum : bandEndSum cp k < 2 * bandStart cp k := bandEndSum_lt_two_mul_bandStart cp k
    have hacc_n : acc ≤ 2 * (c_clk + 2) * n := by
      have h1 : (c_clk + 2) * bandEndSum cp k ≤ (c_clk + 2) * (2 * n) :=
        Nat.mul_le_mul_left (c_clk + 2) (by omega)
      have h2 : (c_clk + 2) * (2 * n) = 2 * (c_clk + 2) * n := by
        rw [← Nat.mul_assoc, Nat.mul_comm (c_clk + 2) 2]
      omega
    have hbudget_alg : (3 * c_clk + 5) * n = 2 * (c_clk + 2) * n + c_clk * n + n := by
      have h1 : (3 * c_clk + 5) * n = 3 * (c_clk * n) + 5 * n := by
        rw [Nat.add_mul, Nat.mul_assoc]
      have h2 : 2 * (c_clk + 2) * n = 2 * (c_clk * n) + 4 * n := by
        rw [Nat.mul_assoc, Nat.add_mul, Nat.mul_add, ← Nat.mul_assoc 2 2 n]
      omega
    unfold findBandClockedAux
    cases hev : evalClockFuel cp (bandStart cp k - 1) (c_clk * n) with
    | none =>
      dsimp only
      unfold evalClockFuel at hev
      have hgt : c_clk * n < clockCost cp (bandStart cp k - 1) := by
        split at hev
        · cases hev
        · rename_i hnot; omega
      have hcc := hclk.2.2.2 (bandStart cp k - 1)
      rw [← hclk.2.2.1 (bandStart cp k - 1)] at hcc
      have hvgt : n < clockVal cp (bandStart cp k - 1) := by
        by_contra hle_v
        have hmul : c_clk * clockVal cp (bandStart cp k - 1) ≤ c_clk * n :=
          Nat.mul_le_mul_left c_clk (by omega)
        omega
      have hlt_b : n < bandEnd cp k := by
        simp only [bandEnd, bandEndFrom]; omega
      refine ⟨hle, Nat.le_of_lt hlt_b, rfl, ?_, (fun h => by cases h), by omega⟩
      simp [Nat.ne_of_lt hlt_b]
    | some v =>
      dsimp only
      have hcost_le : clockCost cp (bandStart cp k - 1) ≤ c_clk * n := by
        unfold evalClockFuel at hev
        split at hev
        · assumption
        · cases hev
      have hv_eq : v = clockVal cp (bandStart cp k - 1) := by
        unfold evalClockFuel at hev
        simp only [hcost_le, ↓reduceIte, Option.some.injEq] at hev
        exact hev.symm
      by_cases hnv : n < v
      · simp only [hnv, ↓reduceIte]
        have hlt_b : n < bandEnd cp k := by
          simp only [bandEnd, bandEndFrom]; rw [← hv_eq]; omega
        refine ⟨hle, Nat.le_of_lt hlt_b, trivial, ?_, (fun h => by cases h), by omega⟩
        simp [Nat.ne_of_lt hlt_b]
      · simp only [hnv, ↓reduceIte]
        by_cases hp2 : pow2Exceeds (v / (unmixFst k + 1) + 1) n = true
        · simp only [hp2, ↓reduceIte]
          have hnlt : n < 2 ^ (v / (unmixFst k + 1) + 1) := (pow2Exceeds_iff _ _).mp hp2
          have hpos_fac : 1 ≤ (unmixFst k + 1) * (v / (unmixFst k + 1) + 1) + bandStart cp k + 2 := by
            omega
          have hle_B : 2 ^ (v / (unmixFst k + 1) + 1) ≤ bandBudget cp k := by
            simp only [bandBudget, bandBudgetFrom, ← hv_eq]
            exact Nat.le_mul_of_pos_right _ hpos_fac
          have hlt_b : n < bandEnd cp k := by
            have := bandBudget_lt_bandEnd cp k; omega
          refine ⟨hle, Nat.le_of_lt hlt_b, trivial, ?_, (fun h => by cases h), by omega⟩
          simp [Nat.ne_of_lt hlt_b]
        · simp only [hp2, Bool.false_eq_true, ↓reduceIte]
          have hb_eq : 2 * bandStart cp k + 2 + v +
              2 ^ (v / (unmixFst k + 1) + 1) *
                ((unmixFst k + 1) * (v / (unmixFst k + 1) + 1) + bandStart cp k + 2) =
              bandEnd cp k := by
            simp only [bandEnd, bandEndFrom, bandBudgetFrom, ← hv_eq]
          rw [hb_eq]
          by_cases hnb : n < bandEnd cp k
          · simp only [hnb, ↓reduceIte]
            refine ⟨hle, Nat.le_of_lt hnb, trivial, ?_, (fun h => by cases h), by omega⟩
            simp [Nat.ne_of_lt hnb]
          · simp only [hnb, ↓reduceIte]
            by_cases hneq : n = bandEnd cp k
            · subst hneq
              simp only [↓reduceIte]
              refine ⟨hle, Nat.le_refl _, trivial, by simp, (fun _ => hv_eq), by omega⟩
            · simp only [hneq, ↓reduceIte]
              have hnext_le : bandStart cp (k + 1) ≤ n := by
                change bandEnd cp k + 1 ≤ n; omega
              have hlt_start : bandStart cp k < bandStart cp (k + 1) := by
                have := bandStart_lt_bandEnd cp k
                change bandStart cp k < bandEnd cp k + 1; omega
              have hnext_fuel : n + 1 - bandStart cp (k + 1) ≤ f := by omega
              have hcc_b : clockCost cp (bandStart cp k - 1) ≤ c_clk * bandEnd cp k := by
                have hcc := hclk.2.2.2 (bandStart cp k - 1)
                rw [← hclk.2.2.1 (bandStart cp k - 1)] at hcc
                have hv_le_b : clockVal cp (bandStart cp k - 1) ≤ bandEnd cp k := by
                  simp only [bandEnd, bandEndFrom]; omega
                exact Nat.le_trans hcc (Nat.mul_le_mul_left c_clk hv_le_b)
              have hb4 : 4 ≤ bandEnd cp k := four_le_bandEnd cp k
              have hstep_le : clockCost cp (bandStart cp k - 1) + bandEnd cp k + 2 ≤
                  (c_clk + 2) * bandEnd cp k := by
                have : (c_clk + 2) * bandEnd cp k = c_clk * bandEnd cp k + 2 * bandEnd cp k :=
                  Nat.add_mul c_clk 2 (bandEnd cp k)
                omega
              have hnext_acc : acc + clockCost cp (bandStart cp k - 1) + bandEnd cp k + 2 ≤
                  (c_clk + 2) * bandEndSum cp (k + 1) := by
                simp only [bandEndSum, Nat.mul_add]
                omega
              exact ih (k + 1) (acc + clockCost cp (bandStart cp k - 1) + bandEnd cp k + 2)
                hnext_le hnext_fuel hnext_acc

/-- Top-level exact specification and linear step-cost bound for `findBandClocked`. -/
theorem findBandClocked_spec {cp : ClockProg} {c_clk : ℕ} {t : ℕ → ℕ}
    (hclk : ValidClock cp c_clk t) {n : ℕ} (hn : 1 ≤ n) :
    let res := findBandClocked cp c_clk n
    bandStart cp res.bandIdx ≤ n ∧
    n ≤ bandEnd cp res.bandIdx ∧
    res.bandStart = bandStart cp res.bandIdx ∧
    res.isEnd = decide (n = bandEnd cp res.bandIdx) ∧
    (res.isEnd = true → res.prevClock = clockVal cp (bandStart cp res.bandIdx - 1)) ∧
    res.stepsUsed ≤ (3 * c_clk + 5) * n + 2 :=
  findBandClockedAux_spec hclk n (n + 1) 0 0 hn (by simp [bandStart]) (by simp [bandEndSum])

/-- Uniqueness of the band containing a given length `n`: if `bandStart cp k ≤ n ≤ bandEnd cp k`,
then `findBandClocked cp c_clk n` returns `bandIdx = k`. -/
theorem findBandClocked_bandIdx_eq {cp : ClockProg} {c_clk : ℕ} {t : ℕ → ℕ}
    (hclk : ValidClock cp c_clk t) {k n : ℕ}
    (hlo : bandStart cp k ≤ n) (hhi : n ≤ bandEnd cp k) :
    (findBandClocked cp c_clk n).bandIdx = k := by
  have hn : 1 ≤ n := Nat.le_trans (bandStart_pos cp k) hlo
  have hspec := findBandClocked_spec hclk hn
  set j := (findBandClocked cp c_clk n).bandIdx
  have hjlo : bandStart cp j ≤ n := hspec.1
  have hjhi : n ≤ bandEnd cp j := hspec.2.1
  have hmono : ∀ a b, a < b → bandEnd cp a < bandStart cp b := by
    intro a b hab
    induction b with
    | zero => omega
    | succ m ih =>
      by_cases heq : a = m
      · subst heq
        change bandEnd cp a < bandEnd cp a + 1; omega
      · have hlt : a < m := by omega
        have hprev := ih hlt
        have hm := bandStart_lt_bandEnd cp m
        change bandEnd cp a < bandEnd cp m + 1; omega
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have := hmono j k hlt; omega
  · have := hmono k j hgt; omega

/-! ## Section 5: Concrete Nondeterministic Word Programs (`NTProg`) and Complexity Classes -/

/-- Execute a concrete finite-state DFA transition table `(step0, step1)` from state `st`
across binary input `x`. -/
def runDFA (step0 step1 : List ℕ) : ℕ → Word → ℕ
  | st, [] => st
  | st, false :: xs => runDFA step0 step1 (step0.getD st 0) xs
  | st, true :: xs => runDFA step0 step1 (step1.getD st 0) xs

/-- Concrete countable clocked nondeterministic word program syntax (`NTProg`). -/
inductive NTProg where
  -- Output a constant Boolean value (cost `1`).
  | constB (b : Bool)
  -- Negate the Boolean output on the current witness branch (cost `1 + cost p`).
  | notP (p : NTProg)
  -- Sequential conjunction of two programs on the same `(x, w)`.
  | andP (p q : NTProg)
  -- Sequential disjunction of two programs on the same `(x, w)`.
  | orP (p q : NTProg)
  -- Test whether input `x` belongs to `1^*` (cost `|x| + 1`).
  | checkUnary
  -- Test whether `|x| = k` (cost `|x| + 1`).
  | checkLenEq (k : ℕ)
  -- Concrete finite-state DFA executor over `{false, true}` (cost `|x| + 1`).
  | dfaProg (start : ℕ) (step0 step1 : List ℕ) (acc : List Bool)
  -- Nondeterministic binary branch consuming 1 bit of witness `w`.
  | branchWitness (p0 p1 : NTProg)
  -- Deterministic witness guard: requires `w = []` before running `p`.
  | detOnly (p : NTProg)
  -- Finite lookup table patch for `|x| < N0`, delegating to `p` for `|x| ≥ N0`.
  | patchFinite (N0 : ℕ) (tbl : List (Word × Bool)) (p : NTProg)
  -- Translational length-shift up: runs `p` on `(true :: x, w)`.
  | shiftSucc (p : NTProg)
  -- Translational length-shift down: on `true :: rest`, runs `p` on `(rest, w)`.
  | shiftPred (p : NTProg)
  -- Alphabet-padding combinator: pads `x` to length `clockVal cp |x|` and runs `p`.
  | padExec (cp : ClockProg) (p : NTProg)
  -- Alphabet-unpadding combinator: unpads `x`, checks `clockVal cp |u| = |x|` within `c_p * |x|`,
  -- and runs `p` on `u`.
  | unpadExec (cp : ClockProg) (c_p : ℕ) (p : NTProg)
  -- Universal nondeterministic simulator on `pairNatWord e u` with honest `(e + 1)` step overhead.
  | univSim
  -- Deterministic exhaustive witness search and complementation at clock `mulC * clockVal cp |x|`.
  | detComplement (cp : ClockProg) (mulC : ℕ) (p : NTProg)
  -- Seiferas–Fischer–Meyer (1978) translational lazy diagonalizer for clock `(cp, c_clk)`.
  | sfmDiag (cp : ClockProg) (c_clk : ℕ)
  deriving DecidableEq, Repr

/-- Bijective Gödel encoding of `NTProg` into `ℕ`. -/
def encodeProg : NTProg → ℕ
  | .constB false => 0
  | .constB true => 1
  | .notP p => 17 * (encodeProg p + 1) + 2
  | .andP p q => 17 * (mixNat (encodeProg p) (encodeProg q) + 1) + 3
  | .orP p q => 17 * (mixNat (encodeProg p) (encodeProg q) + 1) + 4
  | .checkUnary => 5
  | .checkLenEq k => 17 * k + 6
  | .dfaProg st s0 s1 acc =>
    17 * mixNat st (mixNat (encodeNatList s0) (mixNat (encodeNatList s1) (encodeWord acc))) + 7
  | .branchWitness p0 p1 => 17 * (mixNat (encodeProg p0) (encodeProg p1) + 1) + 8
  | .detOnly p => 17 * (encodeProg p + 1) + 9
  | .patchFinite N0 tbl p =>
    17 * (mixNat N0 (mixNat (encodeTable tbl) (encodeProg p)) + 1) + 10
  | .shiftSucc p => 17 * (encodeProg p + 1) + 11
  | .shiftPred p => 17 * (encodeProg p + 1) + 12
  | .padExec cp p => 17 * (mixNat (encodeClockProg cp) (encodeProg p) + 1) + 13
  | .unpadExec cp c_p p =>
    17 * (mixNat (encodeClockProg cp) (mixNat c_p (encodeProg p)) + 1) + 14
  | .univSim => 15
  | .detComplement cp mulC p =>
    17 * (mixNat (encodeClockProg cp) (mixNat mulC (encodeProg p)) + 1) + 16
  | .sfmDiag cp c_clk => 17 * (mixNat (encodeClockProg cp) c_clk + 1)

/-- Total decoding from `ℕ` back to `NTProg`. -/
def decodeProg (n : ℕ) : NTProg :=
  if n = 0 then .constB false
  else if n = 1 then .constB true
  else
    let q := n / 17
    match n % 17 with
    | 0 => if hq : q = 0 then .constB false else
        .sfmDiag (decodeClockProg (unmixFst (q - 1))) (unmixSnd (q - 1))
    | 2 => if hq : q = 0 then .constB false else
        have : q - 1 < n := by omega
        .notP (decodeProg (q - 1))
    | 3 => if hq : q = 0 then .constB false else
        have : unmixFst (q - 1) < n := by have := unmixFst_le (q - 1); omega
        have : unmixSnd (q - 1) < n := by have := unmixSnd_le (q - 1); omega
        .andP (decodeProg (unmixFst (q - 1))) (decodeProg (unmixSnd (q - 1)))
    | 4 => if hq : q = 0 then .constB false else
        have : unmixFst (q - 1) < n := by have := unmixFst_le (q - 1); omega
        have : unmixSnd (q - 1) < n := by have := unmixSnd_le (q - 1); omega
        .orP (decodeProg (unmixFst (q - 1))) (decodeProg (unmixSnd (q - 1)))
    | 5 => .checkUnary
    | 6 => .checkLenEq q
    | 7 =>
      let st := unmixFst q
      let r1 := unmixSnd q
      let s0 := decodeNatList (unmixFst r1)
      let r2 := unmixSnd r1
      let s1 := decodeNatList (unmixFst r2)
      let acc := decodeWord (unmixSnd r2)
      .dfaProg st s0 s1 acc
    | 8 => if hq : q = 0 then .constB false else
        have : unmixFst (q - 1) < n := by have := unmixFst_le (q - 1); omega
        have : unmixSnd (q - 1) < n := by have := unmixSnd_le (q - 1); omega
        .branchWitness (decodeProg (unmixFst (q - 1))) (decodeProg (unmixSnd (q - 1)))
    | 9 => if hq : q = 0 then .constB false else
        have : q - 1 < n := by omega
        .detOnly (decodeProg (q - 1))
    | 10 => if hq : q = 0 then .constB false else
        let N0 := unmixFst (q - 1)
        let sub := unmixSnd (q - 1)
        have hsub : sub ≤ q - 1 := unmixSnd_le (q - 1)
        have : unmixSnd sub < n := by have := unmixSnd_le sub; omega
        .patchFinite N0 (decodeTable (unmixFst sub)) (decodeProg (unmixSnd sub))
    | 11 => if hq : q = 0 then .constB false else
        have : q - 1 < n := by omega
        .shiftSucc (decodeProg (q - 1))
    | 12 => if hq : q = 0 then .constB false else
        have : q - 1 < n := by omega
        .shiftPred (decodeProg (q - 1))
    | 13 => if hq : q = 0 then .constB false else
        have : unmixSnd (q - 1) < n := by have := unmixSnd_le (q - 1); omega
        .padExec (decodeClockProg (unmixFst (q - 1))) (decodeProg (unmixSnd (q - 1)))
    | 14 => if hq : q = 0 then .constB false else
        let cp := decodeClockProg (unmixFst (q - 1))
        let sub := unmixSnd (q - 1)
        have hsub : sub ≤ q - 1 := unmixSnd_le (q - 1)
        have : unmixSnd sub < n := by have := unmixSnd_le sub; omega
        .unpadExec cp (unmixFst sub) (decodeProg (unmixSnd sub))
    | 15 => .univSim
    | 16 => if hq : q = 0 then .constB false else
        let cp := decodeClockProg (unmixFst (q - 1))
        let sub := unmixSnd (q - 1)
        have hsub : sub ≤ q - 1 := unmixSnd_le (q - 1)
        have : unmixSnd sub < n := by have := unmixSnd_le sub; omega
        .detComplement cp (unmixFst sub) (decodeProg (unmixSnd sub))
    | _ => .constB false
termination_by n

/-- Bijective round-trip law `decodeProg (encodeProg p) = p`. -/
@[simp] theorem decodeProg_encodeProg : ∀ p : NTProg, decodeProg (encodeProg p) = p
  | .constB false => by simp [encodeProg, decodeProg]
  | .constB true => by simp [encodeProg, decodeProg]
  | .notP p => by
    conv => lhs; unfold encodeProg decodeProg
    let m := encodeProg p
    simp only [show 17 * (m + 1) + 2 ≠ 0 by omega, show 17 * (m + 1) + 2 ≠ 1 by omega, ↓reduceIte,
      show (17 * (m + 1) + 2) / 17 = m + 1 by omega, show (17 * (m + 1) + 2) % 17 = 2 by omega,
      show m + 1 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel, m, decodeProg_encodeProg p]
  | .andP p q => by
    conv => lhs; unfold encodeProg decodeProg
    let m := mixNat (encodeProg p) (encodeProg q)
    simp only [show 17 * (m + 1) + 3 ≠ 0 by omega, show 17 * (m + 1) + 3 ≠ 1 by omega, ↓reduceIte,
      show (17 * (m + 1) + 3) / 17 = m + 1 by omega, show (17 * (m + 1) + 3) % 17 = 3 by omega,
      show m + 1 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel, m, unmixFst_mixNat, unmixSnd_mixNat,
      decodeProg_encodeProg p, decodeProg_encodeProg q]
  | .orP p q => by
    conv => lhs; unfold encodeProg decodeProg
    let m := mixNat (encodeProg p) (encodeProg q)
    simp only [show 17 * (m + 1) + 4 ≠ 0 by omega, show 17 * (m + 1) + 4 ≠ 1 by omega, ↓reduceIte,
      show (17 * (m + 1) + 4) / 17 = m + 1 by omega, show (17 * (m + 1) + 4) % 17 = 4 by omega,
      show m + 1 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel, m, unmixFst_mixNat, unmixSnd_mixNat,
      decodeProg_encodeProg p, decodeProg_encodeProg q]
  | .checkUnary => by simp [encodeProg, decodeProg]
  | .checkLenEq k => by
    conv => lhs; unfold encodeProg decodeProg
    simp [show 17 * k + 6 ≠ 1 by omega,
      show (17 * k + 6) / 17 = k by omega, show (17 * k + 6) % 17 = 6 by omega]
  | .dfaProg st s0 s1 acc => by
    conv => lhs; unfold encodeProg decodeProg
    let m := mixNat st (mixNat (encodeNatList s0) (mixNat (encodeNatList s1) (encodeWord acc)))
    simp only [show 17 * m + 7 ≠ 0 by omega, show 17 * m + 7 ≠ 1 by omega, ↓reduceIte,
      show (17 * m + 7) / 17 = m by omega, show (17 * m + 7) % 17 = 7 by omega, m,
      unmixFst_mixNat, unmixSnd_mixNat, decodeNatList_encodeNatList, decodeWord_encodeWord]
  | .branchWitness p0 p1 => by
    conv => lhs; unfold encodeProg decodeProg
    let m := mixNat (encodeProg p0) (encodeProg p1)
    simp only [show 17 * (m + 1) + 8 ≠ 0 by omega, show 17 * (m + 1) + 8 ≠ 1 by omega, ↓reduceIte,
      show (17 * (m + 1) + 8) / 17 = m + 1 by omega, show (17 * (m + 1) + 8) % 17 = 8 by omega,
      show m + 1 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel, m, unmixFst_mixNat, unmixSnd_mixNat,
      decodeProg_encodeProg p0, decodeProg_encodeProg p1]
  | .detOnly p => by
    conv => lhs; unfold encodeProg decodeProg
    let m := encodeProg p
    simp only [show 17 * (m + 1) + 9 ≠ 0 by omega, show 17 * (m + 1) + 9 ≠ 1 by omega, ↓reduceIte,
      show (17 * (m + 1) + 9) / 17 = m + 1 by omega, show (17 * (m + 1) + 9) % 17 = 9 by omega,
      show m + 1 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel, m, decodeProg_encodeProg p]
  | .patchFinite N0 tbl p => by
    conv => lhs; unfold encodeProg decodeProg
    let m := mixNat N0 (mixNat (encodeTable tbl) (encodeProg p))
    simp only [show 17 * (m + 1) + 10 ≠ 0 by omega, show 17 * (m + 1) + 10 ≠ 1 by omega, ↓reduceIte,
      show (17 * (m + 1) + 10) / 17 = m + 1 by omega, show (17 * (m + 1) + 10) % 17 = 10 by omega,
      show m + 1 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel, m, unmixFst_mixNat, unmixSnd_mixNat,
      decodeTable_encodeTable, decodeProg_encodeProg p]
  | .shiftSucc p => by
    conv => lhs; unfold encodeProg decodeProg
    let m := encodeProg p
    simp only [show 17 * (m + 1) + 11 ≠ 0 by omega, show 17 * (m + 1) + 11 ≠ 1 by omega, ↓reduceIte,
      show (17 * (m + 1) + 11) / 17 = m + 1 by omega, show (17 * (m + 1) + 11) % 17 = 11 by omega,
      show m + 1 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel, m, decodeProg_encodeProg p]
  | .shiftPred p => by
    conv => lhs; unfold encodeProg decodeProg
    let m := encodeProg p
    simp only [show 17 * (m + 1) + 12 ≠ 0 by omega, show 17 * (m + 1) + 12 ≠ 1 by omega, ↓reduceIte,
      show (17 * (m + 1) + 12) / 17 = m + 1 by omega, show (17 * (m + 1) + 12) % 17 = 12 by omega,
      show m + 1 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel, m, decodeProg_encodeProg p]
  | .padExec cp p => by
    conv => lhs; unfold encodeProg decodeProg
    let m := mixNat (encodeClockProg cp) (encodeProg p)
    simp only [show 17 * (m + 1) + 13 ≠ 0 by omega, show 17 * (m + 1) + 13 ≠ 1 by omega, ↓reduceIte,
      show (17 * (m + 1) + 13) / 17 = m + 1 by omega, show (17 * (m + 1) + 13) % 17 = 13 by omega,
      show m + 1 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel, m, unmixFst_mixNat, unmixSnd_mixNat,
      decodeClockProg_encodeClockProg, decodeProg_encodeProg p]
  | .unpadExec cp c_p p => by
    conv => lhs; unfold encodeProg decodeProg
    let m := mixNat (encodeClockProg cp) (mixNat c_p (encodeProg p))
    simp only [show 17 * (m + 1) + 14 ≠ 0 by omega, show 17 * (m + 1) + 14 ≠ 1 by omega, ↓reduceIte,
      show (17 * (m + 1) + 14) / 17 = m + 1 by omega, show (17 * (m + 1) + 14) % 17 = 14 by omega,
      show m + 1 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel, m, unmixFst_mixNat, unmixSnd_mixNat,
      decodeClockProg_encodeClockProg, decodeProg_encodeProg p]
  | .univSim => by simp [encodeProg, decodeProg]
  | .detComplement cp mulC p => by
    conv => lhs; unfold encodeProg decodeProg
    let m := mixNat (encodeClockProg cp) (mixNat mulC (encodeProg p))
    simp only [show 17 * (m + 1) + 16 ≠ 0 by omega, show 17 * (m + 1) + 16 ≠ 1 by omega, ↓reduceIte,
      show (17 * (m + 1) + 16) / 17 = m + 1 by omega, show (17 * (m + 1) + 16) % 17 = 16 by omega,
      show m + 1 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel, m, unmixFst_mixNat, unmixSnd_mixNat,
      decodeClockProg_encodeClockProg, decodeProg_encodeProg p]
  | .sfmDiag cp c_clk => by
    conv => lhs; unfold encodeProg decodeProg
    let m := mixNat (encodeClockProg cp) c_clk
    simp only [show 17 * (m + 1) ≠ 0 by omega, show 17 * (m + 1) ≠ 1 by omega, ↓reduceIte,
      show (17 * (m + 1)) / 17 = m + 1 by omega, show (17 * (m + 1)) % 17 = 0 by omega,
      show m + 1 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel, m, unmixFst_mixNat, unmixSnd_mixNat,
      decodeClockProg_encodeClockProg]

/-- Step-counted operational semantics of `NTProg`: returns `some (ans, stepsUsed)` with
`stepsUsed ≤ fuel` upon halting within budget `fuel`, or `none` on timeout. -/
def evalNT (p : NTProg) (x w : Word) (fuel : ℕ) : Option (Bool × ℕ) :=
  if hfuel : fuel = 0 then none
  else
    match p with
    | .constB b => some (b, 1)
    | .notP p1 =>
      match evalNT p1 x w (fuel - 1) with
      | none => none
      | some (b, s) => some (!b, s + 1)
    | .andP p1 p2 =>
      match evalNT p1 x w (fuel - 1) with
      | none => none
      | some (b1, s1) =>
        if hs : s1 ≤ fuel - 1 then
          match evalNT p2 x w (fuel - 1 - s1) with
          | none => none
          | some (b2, s2) => some (b1 && b2, s1 + s2 + 1)
        else none
    | .orP p1 p2 =>
      match evalNT p1 x w (fuel - 1) with
      | none => none
      | some (b1, s1) =>
        if hs : s1 ≤ fuel - 1 then
          match evalNT p2 x w (fuel - 1 - s1) with
          | none => none
          | some (b2, s2) => some (b1 || b2, s1 + s2 + 1)
        else none
    | .checkUnary =>
      if x.length + 1 ≤ fuel then some (isUnaryWord x, x.length + 1) else none
    | .checkLenEq k =>
      if x.length + 1 ≤ fuel then some (x.length == k, x.length + 1) else none
    | .dfaProg st s0 s1 acc =>
      if x.length + 1 ≤ fuel then
        let finalSt := runDFA s0 s1 st x
        some (acc.getD finalSt false, x.length + 1)
      else none
    | .branchWitness p0 p1 =>
      match w with
      | [] => some (false, 1)
      | false :: ws =>
        match evalNT p0 x ws (fuel - 1) with
        | none => none
        | some (b, s) => some (b, s + 1)
      | true :: ws =>
        match evalNT p1 x ws (fuel - 1) with
        | none => none
        | some (b, s) => some (b, s + 1)
    | .detOnly p1 =>
      match w with
      | [] =>
        match evalNT p1 x [] (fuel - 1) with
        | none => none
        | some (b, s) => some (b, s + 1)
      | _ :: _ => some (false, 1)
    | .patchFinite N0 tbl p1 =>
      if x.length < N0 then
        if x.length + 1 ≤ fuel then some (lookupTable tbl x, x.length + 1) else none
      else
        match evalNT p1 x w (fuel - 1) with
        | none => none
        | some (b, s) => some (b, s + 1)
    | .shiftSucc p1 =>
      let oh := x.length + 2
      if hoh : oh ≤ fuel then
        match evalNT p1 (true :: x) w (fuel - oh) with
        | none => none
        | some (b, s) => some (b, oh + s)
      else none
    | .shiftPred p1 =>
      if hoh : 2 ≤ fuel then
        match x with
        | true :: rest =>
          match evalNT p1 rest w (fuel - 2) with
          | none => none
          | some (b, s) => some (b, 2 + s)
        | _ => some (false, 2)
      else none
    | .padExec cp p1 =>
      let m := clockVal cp x.length
      let oh := clockCost cp x.length + m + 1
      if hoh : oh ≤ fuel then
        have hpos : 1 ≤ oh := by have := clockCost_pos cp x.length; omega
        if x.length + 1 ≤ m then
          match evalNT p1 (padWord m x) w (fuel - oh) with
          | none => none
          | some (b, s) => some (b, oh + s)
        else some (false, oh)
      else none
    | .unpadExec cp c_p p1 =>
      match stripPad x with
      | none =>
        if x.length + 1 ≤ fuel then some (false, x.length + 1) else none
      | some u =>
        match evalClockFuel cp u.length (c_p * x.length) with
        | none =>
          let oh := x.length + c_p * x.length + 2
          if oh ≤ fuel then some (false, oh) else none
        | some m =>
          let oh := x.length + clockCost cp u.length + 1
          if hoh : oh ≤ fuel then
            have hpos : 1 ≤ oh := by have := clockCost_pos cp u.length; omega
            if m == x.length then
              match evalNT p1 u w (fuel - oh) with
              | none => none
              | some (b, s) => some (b, oh + s)
            else some (false, oh)
          else none
    | .univSim =>
      match unpairNatWord x with
      | none =>
        if x.length + 1 ≤ fuel then some (false, x.length + 1) else none
      | some (e, u) =>
        let oh := e + 1
        if hoh : oh < fuel then
          let subFuel := (fuel - oh) / (e + 1)
          have hlt : subFuel < fuel := by
            have hd : (fuel - oh) / (e + 1) ≤ fuel - oh := Nat.div_le_self _ _
            omega
          match evalNT (decodeProg e) u w subFuel with
          | none => none
          | some (b, s) => some (b, oh + (e + 1) * s)
        else none
    | .detComplement cp mulC p1 =>
      let B := mulC * clockVal cp x.length
      let oh := clockCost cp x.length + 2 ^ (B + 1) * (B + 1) + 1
      if hoh : oh ≤ fuel then
        have hlt : B < fuel := by
          have hp : B + 1 < 2 ^ (B + 1) := Nat.lt_two_pow_self
          have hm : 2 ^ (B + 1) ≤ 2 ^ (B + 1) * (B + 1) := Nat.le_mul_of_pos_right _ (by omega)
          omega
        let hasAcc :=
          (wordsUpTo B).any (fun w' => (evalNT p1 x w' B).map Prod.fst == some true)
        some (!hasAcc, oh)
      else none
    | .sfmDiag cp c_clk =>
      let n := x.length
      if !isUnaryWord x || n == 0 then
        if n + 1 ≤ fuel then some (false, n + 1) else none
      else
        let res := findBandClocked cp c_clk n
        let e := unmixFst res.bandIdx
        if res.isEnd then
          let S := res.prevClock / (e + 1)
          let B := 2 ^ (S + 1) * ((e + 1) * (S + 1) + res.bandStart + 2)
          let cost := n + 1 + res.stepsUsed + B + 1
          if hcost : cost ≤ fuel then
            have hlt : S < fuel := by
              have hp : S + 1 < 2 ^ (S + 1) := Nat.lt_two_pow_self
              have hm : 2 ^ (S + 1) ≤ B :=
                Nat.le_mul_of_pos_right _ (by omega)
              omega
            let hasAcc :=
              (wordsUpTo S).any (fun w' =>
                (evalNT (decodeProg e) (unary res.bandStart) w' S).map Prod.fst == some true)
            some (!hasAcc, cost)
          else none
        else
          let S := clockVal cp n / (e + 1)
          let cost := n + 1 + res.stepsUsed + clockCost cp n + (e + 1) * S + n + 3
          if hcost : cost ≤ fuel then
            have hlt : S < fuel := by
              have hm : S ≤ (e + 1) * S := Nat.le_mul_of_pos_left S (by omega)
              omega
            if w.length ≤ S then
              let acc :=
                ((evalNT (decodeProg e) (unary (n + 1)) w S).map Prod.fst == some true)
              some (acc, cost)
            else
              some (false, cost)
          else none
termination_by fuel

/-- Boolean output projection of `evalNT`. -/
def evalOut (p : NTProg) (x w : Word) (fuel : ℕ) : Option Bool :=
  (evalNT p x w fuel).map Prod.fst

/-- Measured step-count projection of `evalNT`. -/
def StepCount (p : NTProg) (x w : Word) (fuel : ℕ) : Option ℕ :=
  (evalNT p x w fuel).map Prod.snd

/-- Every halting run of `evalNT` reports a step count within its allocated `fuel`. -/
theorem evalNT_steps_le (p : NTProg) (x w : Word) (fuel : ℕ) {b : Bool} {s : ℕ}
    (h : evalNT p x w fuel = some (b, s)) : s ≤ fuel := by
  by_cases hfuel : fuel = 0
  · subst hfuel; unfold evalNT at h; simp at h
  · cases p with
    | constB b0 =>
      unfold evalNT at h; simp only [hfuel, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at h
      omega
    | notP p1 =>
      unfold evalNT at h; simp only [hfuel, ↓reduceDIte] at h
      cases h1 : evalNT p1 x w (fuel - 1) with
      | none => simp [h1] at h
      | some r =>
        simp only [h1, Option.some.injEq, Prod.mk.injEq] at h
        have ih := evalNT_steps_le p1 x w (fuel - 1) h1
        omega
    | andP p1 p2 =>
      unfold evalNT at h; simp only [hfuel, ↓reduceDIte] at h
      cases h1 : evalNT p1 x w (fuel - 1) with
      | none => simp [h1] at h
      | some r1 =>
        simp only [h1] at h
        split at h
        · rename_i hs1
          cases h2 : evalNT p2 x w (fuel - 1 - r1.2) with
          | none => simp [h2] at h
          | some r2 =>
            simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
            have ih2 := evalNT_steps_le p2 x w (fuel - 1 - r1.2) h2
            omega
        · cases h
    | orP p1 p2 =>
      unfold evalNT at h; simp only [hfuel, ↓reduceDIte] at h
      cases h1 : evalNT p1 x w (fuel - 1) with
      | none => simp [h1] at h
      | some r1 =>
        simp only [h1] at h
        split at h
        · rename_i hs1
          cases h2 : evalNT p2 x w (fuel - 1 - r1.2) with
          | none => simp [h2] at h
          | some r2 =>
            simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
            have ih2 := evalNT_steps_le p2 x w (fuel - 1 - r1.2) h2
            omega
        · cases h
    | checkUnary =>
      unfold evalNT at h; simp only [hfuel, ↓reduceDIte] at h
      split at h <;> simp_all
    | checkLenEq k =>
      unfold evalNT at h; simp only [hfuel, ↓reduceDIte] at h
      split at h <;> simp_all
    | dfaProg st s0 s1 acc =>
      unfold evalNT at h; simp only [hfuel, ↓reduceDIte] at h
      split at h <;> simp_all
    | branchWitness p0 p1 =>
      unfold evalNT at h; simp only [hfuel, ↓reduceDIte] at h
      cases w with
      | nil => simp at h; omega
      | cons bw ws =>
        cases bw with
        | false =>
          cases h1 : evalNT p0 x ws (fuel - 1) with
          | none => simp [h1] at h
          | some r =>
            simp only [h1, Option.some.injEq, Prod.mk.injEq] at h
            have ih := evalNT_steps_le p0 x ws (fuel - 1) h1
            omega
        | true =>
          cases h1 : evalNT p1 x ws (fuel - 1) with
          | none => simp [h1] at h
          | some r =>
            simp only [h1, Option.some.injEq, Prod.mk.injEq] at h
            have ih := evalNT_steps_le p1 x ws (fuel - 1) h1
            omega
    | detOnly p1 =>
      unfold evalNT at h; simp only [hfuel, ↓reduceDIte] at h
      cases w with
      | nil =>
        cases h1 : evalNT p1 x [] (fuel - 1) with
        | none => simp [h1] at h
        | some r =>
          simp only [h1, Option.some.injEq, Prod.mk.injEq] at h
          have ih := evalNT_steps_le p1 x [] (fuel - 1) h1
          omega
      | cons _ _ => simp at h; omega
    | patchFinite N0 tbl p1 =>
      unfold evalNT at h; simp only [hfuel, ↓reduceDIte] at h
      split at h
      · split at h <;> simp_all
      · cases h1 : evalNT p1 x w (fuel - 1) with
        | none => simp [h1] at h
        | some r =>
          simp only [h1, Option.some.injEq, Prod.mk.injEq] at h
          have ih := evalNT_steps_le p1 x w (fuel - 1) h1
          omega
    | shiftSucc p1 =>
      unfold evalNT at h; simp only [hfuel, ↓reduceDIte] at h
      split at h
      · rename_i hoh
        cases h1 : evalNT p1 (true :: x) w (fuel - (x.length + 2)) with
        | none => simp [h1] at h
        | some r =>
          simp only [h1, Option.some.injEq, Prod.mk.injEq] at h
          have ih := evalNT_steps_le p1 (true :: x) w (fuel - (x.length + 2)) h1
          omega
      · cases h
    | shiftPred p1 =>
      unfold evalNT at h; simp only [hfuel, ↓reduceDIte] at h
      split at h
      · rename_i hoh
        cases x with
        | nil => simp at h; omega
        | cons bx rest =>
          cases bx with
          | false => simp at h; omega
          | true =>
            cases h1 : evalNT p1 rest w (fuel - 2) with
            | none => simp [h1] at h
            | some r =>
              simp only [h1, Option.some.injEq, Prod.mk.injEq] at h
              have ih := evalNT_steps_le p1 rest w (fuel - 2) h1
              omega
      · cases h
    | padExec cp p1 =>
      unfold evalNT at h; simp only [hfuel, ↓reduceDIte] at h
      split at h
      · rename_i hoh
        split at h
        · cases h1 : evalNT p1 (padWord (clockVal cp x.length) x) w
              (fuel - (clockCost cp x.length + clockVal cp x.length + 1)) with
          | none => simp [h1] at h
          | some r =>
            simp only [h1, Option.some.injEq, Prod.mk.injEq] at h
            have hpos := clockCost_pos cp x.length
            have ih := evalNT_steps_le p1 (padWord (clockVal cp x.length) x) w
              (fuel - (clockCost cp x.length + clockVal cp x.length + 1)) h1
            omega
        · simp at h; omega
      · cases h
    | unpadExec cp c_p p1 =>
      unfold evalNT at h; simp only [hfuel, ↓reduceDIte] at h
      cases hsp : stripPad x with
      | none => simp [hsp] at h; omega
      | some u =>
        simp only [hsp] at h
        cases hec : evalClockFuel cp u.length (c_p * x.length) with
        | none => simp [hec] at h; omega
        | some m =>
          simp only [hec] at h
          split at h
          · rename_i hoh
            split at h
            · cases h1 : evalNT p1 u w (fuel - (x.length + clockCost cp u.length + 1)) with
              | none => simp [h1] at h
              | some r =>
                simp only [h1, Option.some.injEq, Prod.mk.injEq] at h
                have hpos := clockCost_pos cp u.length
                have ih := evalNT_steps_le p1 u w
                  (fuel - (x.length + clockCost cp u.length + 1)) h1
                omega
            · simp at h; omega
          · cases h
    | univSim =>
      unfold evalNT at h; simp only [hfuel, ↓reduceDIte] at h
      cases hup : unpairNatWord x with
      | none => simp [hup] at h; omega
      | some eu =>
        simp only [hup] at h
        split at h
        · rename_i hoh
          have hlt : (fuel - (eu.1 + 1)) / (eu.1 + 1) < fuel := by
            have := Nat.div_le_self (fuel - (eu.1 + 1)) (eu.1 + 1); omega
          cases h1 : evalNT (decodeProg eu.1) eu.2 w ((fuel - (eu.1 + 1)) / (eu.1 + 1)) with
          | none => simp [h1] at h
          | some r =>
            simp only [h1, Option.some.injEq, Prod.mk.injEq] at h
            have ih := evalNT_steps_le (decodeProg eu.1) eu.2 w
              ((fuel - (eu.1 + 1)) / (eu.1 + 1)) h1
            have hmul : (eu.1 + 1) * r.2 ≤ fuel - (eu.1 + 1) := by
              calc (eu.1 + 1) * r.2
                  ≤ (eu.1 + 1) * ((fuel - (eu.1 + 1)) / (eu.1 + 1)) :=
                    Nat.mul_le_mul_left (eu.1 + 1) ih
                _ ≤ fuel - (eu.1 + 1) := Nat.mul_div_le _ _
            omega
        · cases h
    | detComplement cp mulC p1 =>
      unfold evalNT at h; simp only [hfuel, ↓reduceDIte] at h
      split at h <;> simp_all
    | sfmDiag cp c_clk =>
      unfold evalNT at h; simp only [hfuel, ↓reduceDIte] at h
      split at h
      · split at h <;> simp_all
      · split at h
        · split at h <;> simp_all
        · split at h
          · split at h <;> simp_all
          · cases h
termination_by fuel

/-- Fuel monotonicity of `evalNT`: increasing `fuel` preserves both output and exact step count. -/
theorem evalNT_mono (p : NTProg) (x w : Word) {f1 f2 : ℕ} {res : Bool × ℕ}
    (hle : f1 ≤ f2) (h : evalNT p x w f1 = some res) :
    evalNT p x w f2 = some res := by
  by_cases hf1 : f1 = 0
  · subst hf1; unfold evalNT at h; simp at h
  · have hf2 : f2 ≠ 0 := by omega
    cases p with
    | constB b0 =>
      unfold evalNT at h ⊢; simp [hf1, hf2] at h ⊢; exact h
    | notP p1 =>
      unfold evalNT at h ⊢; simp only [hf1, hf2, ↓reduceDIte] at h ⊢
      cases h1 : evalNT p1 x w (f1 - 1) with
      | none => simp [h1] at h
      | some r =>
        rw [h1] at h
        rw [evalNT_mono p1 x w (by omega) h1]
        exact h
    | andP p1 p2 =>
      unfold evalNT at h ⊢; simp only [hf1, hf2, ↓reduceDIte] at h ⊢
      cases h1 : evalNT p1 x w (f1 - 1) with
      | none => simp [h1] at h
      | some r1 =>
        rcases r1 with ⟨b1, s1⟩
        rw [h1] at h
        rw [evalNT_mono p1 x w (by omega) h1]
        dsimp only at h ⊢
        split at h
        · rename_i hs1
          have hs2 : s1 ≤ f2 - 1 := by omega
          simp only [hs2, ↓reduceDIte]
          cases h2 : evalNT p2 x w (f1 - 1 - s1) with
          | none => simp [h2] at h
          | some r2 =>
            rw [h2] at h
            rw [evalNT_mono p2 x w (by omega) h2]
            exact h
        · cases h
    | orP p1 p2 =>
      unfold evalNT at h ⊢; simp only [hf1, hf2, ↓reduceDIte] at h ⊢
      cases h1 : evalNT p1 x w (f1 - 1) with
      | none => simp [h1] at h
      | some r1 =>
        rcases r1 with ⟨b1, s1⟩
        rw [h1] at h
        rw [evalNT_mono p1 x w (by omega) h1]
        dsimp only at h ⊢
        split at h
        · rename_i hs1
          have hs2 : s1 ≤ f2 - 1 := by omega
          simp only [hs2, ↓reduceDIte]
          cases h2 : evalNT p2 x w (f1 - 1 - s1) with
          | none => simp [h2] at h
          | some r2 =>
            rw [h2] at h
            rw [evalNT_mono p2 x w (by omega) h2]
            exact h
        · cases h
    | checkUnary =>
      unfold evalNT at h ⊢; simp only [hf1, hf2, ↓reduceDIte] at h ⊢
      split at h
      · rename_i hlen; simp [show x.length + 1 ≤ f2 by omega]; exact Option.some.inj h
      · cases h
    | checkLenEq k =>
      unfold evalNT at h ⊢; simp only [hf1, hf2, ↓reduceDIte] at h ⊢
      split at h
      · rename_i hlen; simp [show x.length + 1 ≤ f2 by omega]; exact Option.some.inj h
      · cases h
    | dfaProg st s0 s1 acc =>
      unfold evalNT at h ⊢; simp only [hf1, hf2, ↓reduceDIte] at h ⊢
      split at h
      · rename_i hlen; simp [show x.length + 1 ≤ f2 by omega]; exact Option.some.inj h
      · cases h
    | branchWitness p0 p1 =>
      unfold evalNT at h ⊢; simp only [hf1, hf2, ↓reduceDIte] at h ⊢
      cases w with
      | nil => exact h
      | cons bw ws =>
        cases bw with
        | false =>
          dsimp only at h ⊢
          cases h1 : evalNT p0 x ws (f1 - 1) with
          | none => simp [h1] at h
          | some r =>
            rw [h1] at h; rw [evalNT_mono p0 x ws (by omega) h1]; exact h
        | true =>
          dsimp only at h ⊢
          cases h1 : evalNT p1 x ws (f1 - 1) with
          | none => simp [h1] at h
          | some r =>
            rw [h1] at h; rw [evalNT_mono p1 x ws (by omega) h1]; exact h
    | detOnly p1 =>
      unfold evalNT at h ⊢; simp only [hf1, hf2, ↓reduceDIte] at h ⊢
      cases w with
      | nil =>
        cases h1 : evalNT p1 x [] (f1 - 1) with
        | none => simp [h1] at h
        | some r =>
          rw [h1] at h; rw [evalNT_mono p1 x [] (by omega) h1]; exact h
      | cons _ _ => exact h
    | patchFinite N0 tbl p1 =>
      unfold evalNT at h ⊢; simp only [hf1, hf2, ↓reduceDIte] at h ⊢
      split at h
      · rename_i hlt; simp only [hlt, ↓reduceIte]
        split at h
        · rename_i hlen; simp [show x.length + 1 ≤ f2 by omega]; exact Option.some.inj h
        · cases h
      · rename_i hge; simp only [hge, ↓reduceIte]
        cases h1 : evalNT p1 x w (f1 - 1) with
        | none => simp [h1] at h
        | some r =>
          rw [h1] at h; rw [evalNT_mono p1 x w (by omega) h1]; exact h
    | shiftSucc p1 =>
      unfold evalNT at h ⊢; simp only [hf1, hf2, ↓reduceDIte] at h ⊢
      split at h
      · rename_i hoh
        have hoh2 : x.length + 2 ≤ f2 := by omega
        simp only [hoh2, ↓reduceDIte]
        cases h1 : evalNT p1 (true :: x) w (f1 - (x.length + 2)) with
        | none => simp [h1] at h
        | some r =>
          rw [h1] at h; rw [evalNT_mono p1 (true :: x) w (by omega) h1]; exact h
      · cases h
    | shiftPred p1 =>
      unfold evalNT at h ⊢; simp only [hf1, hf2, ↓reduceDIte] at h ⊢
      split at h
      · rename_i hoh
        have hoh2 : 2 ≤ f2 := by omega
        simp only [hoh2, ↓reduceDIte]
        cases x with
        | nil => exact h
        | cons bx rest =>
          cases bx with
          | false => exact h
          | true =>
            dsimp only at h ⊢
            cases h1 : evalNT p1 rest w (f1 - 2) with
            | none => simp [h1] at h
            | some r =>
              rw [h1] at h; rw [evalNT_mono p1 rest w (by omega) h1]; exact h
      · cases h
    | padExec cp p1 =>
      unfold evalNT at h ⊢; simp only [hf1, hf2, ↓reduceDIte] at h ⊢
      split at h
      · rename_i hoh
        have hpos := clockCost_pos cp x.length
        have hoh2 : clockCost cp x.length + clockVal cp x.length + 1 ≤ f2 := by omega
        simp only [hoh2, ↓reduceDIte]
        split at h
        · rename_i hpad; simp only [hpad, ↓reduceIte]
          cases h1 : evalNT p1 (padWord (clockVal cp x.length) x) w
              (f1 - (clockCost cp x.length + clockVal cp x.length + 1)) with
          | none => simp [h1] at h
          | some r =>
            rw [h1] at h
            rw [evalNT_mono p1 (padWord (clockVal cp x.length) x) w (by omega) h1]
            exact h
        · rename_i hnpad; simp only [hnpad, ↓reduceIte]; exact h
      · cases h
    | unpadExec cp c_p p1 =>
      unfold evalNT at h ⊢; simp only [hf1, hf2, ↓reduceDIte] at h ⊢
      cases hsp : stripPad x with
      | none =>
        simp only [hsp] at h ⊢
        split at h
        · rename_i hlen; simp [show x.length + 1 ≤ f2 by omega]; exact Option.some.inj h
        · cases h
      | some u =>
        simp only [hsp] at h ⊢
        cases hec : evalClockFuel cp u.length (c_p * x.length) with
        | none =>
          simp only [hec] at h ⊢
          split at h
          · rename_i hlen
            simp [show x.length + c_p * x.length + 2 ≤ f2 by omega]; exact Option.some.inj h
          · cases h
        | some m =>
          simp only [hec] at h ⊢
          split at h
          · rename_i hoh
            have hpos := clockCost_pos cp u.length
            have hoh2 : x.length + clockCost cp u.length + 1 ≤ f2 := by omega
            simp only [hoh2, ↓reduceDIte]
            split at h
            · rename_i heqm; simp only [heqm, ↓reduceIte]
              cases h1 : evalNT p1 u w (f1 - (x.length + clockCost cp u.length + 1)) with
              | none => simp [h1] at h
              | some r =>
                rw [h1] at h
                rw [evalNT_mono p1 u w (by omega) h1]
                exact h
            · rename_i hneqm; simp only [hneqm]; exact h
          · cases h
    | univSim =>
      unfold evalNT at h ⊢; simp only [hf1, hf2, ↓reduceDIte] at h ⊢
      cases hup : unpairNatWord x with
      | none =>
        simp only [hup] at h ⊢
        split at h
        · rename_i hlen; simp [show x.length + 1 ≤ f2 by omega]; exact Option.some.inj h
        · cases h
      | some eu =>
        simp only [hup] at h ⊢
        split at h
        · rename_i hoh
          have hoh2 : eu.1 + 1 < f2 := by omega
          simp only [hoh2, ↓reduceDIte]
          have hlt : (f1 - (eu.1 + 1)) / (eu.1 + 1) < f1 := by
            have := Nat.div_le_self (f1 - (eu.1 + 1)) (eu.1 + 1); omega
          have hdiv_le : (f1 - (eu.1 + 1)) / (eu.1 + 1) ≤ (f2 - (eu.1 + 1)) / (eu.1 + 1) :=
            Nat.div_le_div_right (by omega)
          cases h1 : evalNT (decodeProg eu.1) eu.2 w ((f1 - (eu.1 + 1)) / (eu.1 + 1)) with
          | none => simp [h1] at h
          | some r =>
            rw [h1] at h
            rw [evalNT_mono (decodeProg eu.1) eu.2 w hdiv_le h1]
            exact h
        · cases h
    | detComplement cp mulC p1 =>
      unfold evalNT at h ⊢; simp only [hf1, hf2, ↓reduceDIte] at h ⊢
      split at h
      · rename_i hoh
        have hoh2 : clockCost cp x.length +
            2 ^ (mulC * clockVal cp x.length + 1) * (mulC * clockVal cp x.length + 1) + 1 ≤ f2 := by
          omega
        simp only [hoh2, ↓reduceDIte]
        exact h
      · cases h
    | sfmDiag cp c_clk =>
      unfold evalNT at h ⊢; simp only [hf1, hf2, ↓reduceDIte] at h ⊢
      split at h
      · rename_i hnu; simp only [hnu, ↓reduceIte]
        split at h
        · rename_i hlen; simp [show x.length + 1 ≤ f2 by omega]; exact Option.some.inj h
        · cases h
      · rename_i hu; simp only [hu]
        split at h
        · rename_i hend; simp only [hend, ↓reduceIte]
          split at h
          · rename_i hcost
            simp only [show x.length + 1 + (findBandClocked cp c_clk x.length).stepsUsed +
                2 ^ ((findBandClocked cp c_clk x.length).prevClock /
                  (unmixFst (findBandClocked cp c_clk x.length).bandIdx + 1) + 1) *
                ((unmixFst (findBandClocked cp c_clk x.length).bandIdx + 1) *
                  ((findBandClocked cp c_clk x.length).prevClock /
                    (unmixFst (findBandClocked cp c_clk x.length).bandIdx + 1) + 1) +
                  (findBandClocked cp c_clk x.length).bandStart + 2) + 1 ≤ f2 by omega,
              ↓reduceDIte]
            exact h
          · cases h
        · rename_i hnotend; simp only [hnotend]
          split at h
          · rename_i hcost
            simp only [show x.length + 1 + (findBandClocked cp c_clk x.length).stepsUsed +
                clockCost cp x.length +
                (unmixFst (findBandClocked cp c_clk x.length).bandIdx + 1) *
                  (clockVal cp x.length /
                    (unmixFst (findBandClocked cp c_clk x.length).bandIdx + 1)) +
                x.length + 3 ≤ f2 by omega,
              ↓reduceDIte]
            exact h
          · cases h
termination_by f1

/-- Fuel monotonicity projected onto `evalOut`. -/
theorem evalOut_mono {p : NTProg} {x w : Word} {f1 f2 : ℕ} {b : Bool}
    (hle : f1 ≤ f2) (h : evalOut p x w f1 = some b) : evalOut p x w f2 = some b := by
  unfold evalOut at h ⊢
  cases he : evalNT p x w f1 with
  | none => simp [he] at h
  | some r =>
    simp only [he, Option.map_some, Option.some.injEq] at h
    rw [evalNT_mono p x w hle he]
    simp [h]

/-- `p` accepts `x` using witness `w` within `T` steps (enforcing `|w| ≤ T`). -/
def AcceptsWithIn (p : NTProg) (x w : Word) (T : ℕ) : Prop :=
  w.length ≤ T ∧ evalOut p x w T = some true

/-- `p` accepts `x` within `T` steps (there exists a witness of length `≤ T`). -/
def AcceptsIn (p : NTProg) (x : Word) (T : ℕ) : Prop :=
  ∃ w : Word, AcceptsWithIn p x w T

/-- `p` accepts `x` in some finite step budget. -/
def Accepts (p : NTProg) (x : Word) : Prop :=
  ∃ T : ℕ, AcceptsIn p x T

/-- Monotonicity of `AcceptsWithIn` in the step budget. -/
theorem acceptsWithIn_mono {p : NTProg} {x w : Word} {T1 T2 : ℕ}
    (hle : T1 ≤ T2) (h : AcceptsWithIn p x w T1) : AcceptsWithIn p x w T2 :=
  ⟨Nat.le_trans h.1 hle, evalOut_mono hle h.2⟩

/-- Monotonicity of `AcceptsIn` in the step budget. -/
theorem acceptsIn_mono {p : NTProg} {x : Word} {T1 T2 : ℕ}
    (hle : T1 ≤ T2) (h : AcceptsIn p x T1) : AcceptsIn p x T2 :=
  let ⟨w, hw⟩ := h
  ⟨w, acceptsWithIn_mono hle hw⟩

/-- Exact equivalence between bounded witness acceptance and finite enumeration over `wordsUpTo`. -/
theorem acceptsIn_iff_any_wordsUpTo (p : NTProg) (x : Word) (T : ℕ) :
    AcceptsIn p x T ↔
      (wordsUpTo T).any (fun w => evalOut p x w T == some true) = true := by
  simp only [AcceptsIn, AcceptsWithIn, List.any_eq_true, mem_wordsUpTo_iff, beq_iff_eq]

/-- Unambiguity predicate: on every input `x`, at most one witness word `w` causes `p` to accept
(in any finite step budget). -/
def UnambiguousNTProg (p : NTProg) : Prop :=
  ∀ (x w1 w2 : Word) (T1 T2 : ℕ),
    AcceptsWithIn p x w1 T1 → AcceptsWithIn p x w2 T2 → w1 = w2

/-- Deterministic time class `DTIME(t)`: decided on the empty witness tape `[]` within
`c * t(|x|)` steps for a fixed constant `c > 0`. -/
def InDTIME (t : ℕ → ℕ) (L : Language) : Prop :=
  ∃ (p : NTProg) (c : ℕ), 0 < c ∧
    ∀ x : Word, evalOut p x [] (c * t x.length) = some (L x)

/-- Nondeterministic time class `NTIME(t)` (Seiferas–Fischer–Meyer 1978): some `NTProg` `p`
accepts soundly (`Accepts p x → L x = true`) and accepts every `x ∈ L` within `c * t(|x|)` steps. -/
def InNTIME (t : ℕ → ℕ) (L : Language) : Prop :=
  ∃ (p : NTProg) (c : ℕ), 0 < c ∧
    (∀ x : Word, Accepts p x → L x = true) ∧
    (∀ x : Word, L x = true → AcceptsIn p x (c * t x.length))

/-- Co-nondeterministic time class `co-NTIME(t)`: complement lies in `InNTIME t`. -/
def InCoNTIME (t : ℕ → ℕ) (L : Language) : Prop :=
  InNTIME t (fun x => !L x)

/-- Unambiguous nondeterministic time class `UP(t)`: accepted in `NTIME(t)` by an
`UnambiguousNTProg`. -/
def InUP (t : ℕ → ℕ) (L : Language) : Prop :=
  ∃ (p : NTProg) (c : ℕ), 0 < c ∧ UnambiguousNTProg p ∧
    (∀ x : Word, Accepts p x → L x = true) ∧
    (∀ x : Word, L x = true → AcceptsIn p x (c * t x.length))

/-- Deterministic polynomial time `P = ⋃_k DTIME((n + 2)^k)`. -/
def InP (L : Language) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ InDTIME (fun n => (n + 2) ^ k) L

/-- Nondeterministic polynomial time `NP = ⋃_k NTIME((n + 2)^k)`. -/
def InNP (L : Language) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ InNTIME (fun n => (n + 2) ^ k) L

/-- Co-nondeterministic polynomial time `coNP`. -/
def InCoNP (L : Language) : Prop :=
  InNP (fun x => !L x)

/-- Unambiguous polynomial time `UP = ⋃_k UP((n + 2)^k)`. -/
def InUPPoly (L : Language) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ InUP (fun n => (n + 2) ^ k) L

/-- Deterministic linear-exponential time `E = ⋃_c DTIME(2^(c * n))`. -/
def InE (L : Language) : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ InDTIME (fun n => 2 ^ (c * n)) L

/-- Nondeterministic linear-exponential time `NE = ⋃_c NTIME(2^(c * n))`. -/
def InNE (L : Language) : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ InNTIME (fun n => 2 ^ (c * n)) L

/-- Deterministic exponential time `EXP = ⋃_k DTIME(2^((n + 2)^k))`. -/
def InEXP (L : Language) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ InDTIME (fun n => 2 ^ ((n + 2) ^ k)) L

/-- Nondeterministic exponential time `NEXP = ⋃_k NTIME(2^((n + 2)^k))`. -/
def InNEXP (L : Language) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ InNTIME (fun n => 2 ^ ((n + 2) ^ k)) L

/-- Exact acceptance characterization for `InNTIME`: once `T ≥ c * t |x|`, `AcceptsIn p x T`
holds iff `L x = true`. -/
theorem inNTIME_acceptsIn_iff {t : ℕ → ℕ} {L : Language} {p : NTProg} {c : ℕ}
    (hsound : ∀ x, Accepts p x → L x = true)
    (hcomp : ∀ x, L x = true → AcceptsIn p x (c * t x.length))
    {x : Word} {T : ℕ} (hT : c * t x.length ≤ T) :
    AcceptsIn p x T ↔ L x = true := by
  constructor
  · intro h; exact hsound x ⟨T, h⟩
  · intro h; exact acceptsIn_mono hT (hcomp x h)

/-- Monotonicity of `InDTIME` under big-O dominance `∀ n, t1 n ≤ M * t2 n`. -/
theorem inDTIME_mono {t1 t2 : ℕ → ℕ} {L : Language} (M : ℕ) (hM : 0 < M)
    (hdom : ∀ n, t1 n ≤ M * t2 n) (hL : InDTIME t1 L) : InDTIME t2 L := by
  rcases hL with ⟨p, c, hc, hp⟩
  refine ⟨p, c * M, Nat.mul_pos hc hM, fun x => ?_⟩
  have hle : c * t1 x.length ≤ c * M * t2 x.length := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left c (hdom x.length)
  exact evalOut_mono hle (hp x)

/-- Monotonicity of `InNTIME` under big-O dominance `∀ n, t1 n ≤ M * t2 n`. -/
theorem inNTIME_mono {t1 t2 : ℕ → ℕ} {L : Language} (M : ℕ) (hM : 0 < M)
    (hdom : ∀ n, t1 n ≤ M * t2 n) (hL : InNTIME t1 L) : InNTIME t2 L := by
  rcases hL with ⟨p, c, hc, hsound, hcomp⟩
  refine ⟨p, c * M, Nat.mul_pos hc hM, hsound, fun x hx => ?_⟩
  have hle : c * t1 x.length ≤ c * M * t2 x.length := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left c (hdom x.length)
  exact acceptsIn_mono hle (hcomp x hx)

/-- `DTIME(t)` is closed under complement for every bound `t` satisfying `∀ n, 1 ≤ t n`. -/
theorem inDTIME_compl {t : ℕ → ℕ} (ht : ∀ n, 1 ≤ t n) {L : Language} (hL : InDTIME t L) :
    InDTIME t (fun x => !L x) := by
  rcases hL with ⟨p, c, hc, hp⟩
  refine ⟨.notP p, c + 1, by omega, fun x => ?_⟩
  have hpos : 1 ≤ c * t x.length := Nat.mul_pos hc (ht x.length)
  have hle : c * t x.length ≤ (c + 1) * t x.length - 1 := by
    have : (c + 1) * t x.length = c * t x.length + t x.length := by
      rw [Nat.add_mul, Nat.one_mul]
    have := ht x.length; omega
  have hp' := evalOut_mono hle (hp x)
  unfold evalOut at hp' ⊢
  have hne : (c + 1) * t x.length ≠ 0 := by have := ht x.length; omega
  conv => lhs; unfold evalNT
  simp only [hne, ↓reduceDIte]
  cases he : evalNT p x [] ((c + 1) * t x.length - 1) with
  | none => simp [he] at hp'
  | some r => simp [he] at hp' ⊢; exact hp'

/-- Every deterministic `DTIME(t)` language (`1 ≤ t n`) belongs to `UP(t)` via `detOnly`. -/
theorem inDTIME_subset_inUP {t : ℕ → ℕ} (ht : ∀ n, 1 ≤ t n) {L : Language} (hL : InDTIME t L) :
    InUP t L := by
  rcases hL with ⟨p, c, hc, hp⟩
  refine ⟨.detOnly p, c + 1, by omega, ?_, ?_, ?_⟩
  · intro x w1 w2 T1 T2 h1 h2
    have hw_nil : ∀ w T, AcceptsWithIn (.detOnly p) x w T → w = [] := by
      intro w T hw
      rcases hw with ⟨_, hout⟩
      unfold evalOut at hout
      cases T with
      | zero => unfold evalNT at hout; simp at hout
      | succ T' =>
        unfold evalNT at hout; simp only [Nat.succ_ne_zero, ↓reduceDIte] at hout
        cases w with
        | nil => rfl
        | cons _ _ => simp at hout
    rw [hw_nil w1 T1 h1, hw_nil w2 T2 h2]
  · intro x ⟨T, w, _, hout⟩
    unfold evalOut at hout
    cases T with
    | zero => unfold evalNT at hout; simp at hout
    | succ T' =>
      unfold evalNT at hout
      simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel] at hout
      cases w with
      | cons _ _ => simp at hout
      | nil =>
        cases he : evalNT p x [] T' with
        | none => simp [he] at hout
        | some r =>
          simp only [he, Option.map_some, Option.some.injEq] at hout
          have hmax := evalNT_mono p x [] (Nat.le_max_left T' (c * t x.length)) he
          have hp_max := evalOut_mono (Nat.le_max_right T' (c * t x.length)) (hp x)
          unfold evalOut at hp_max
          rw [hmax] at hp_max
          simp only [Option.map_some, Option.some.injEq] at hp_max
          rw [← hp_max, hout]
  · intro x hx
    refine ⟨[], Nat.zero_le _, ?_⟩
    have hle : c * t x.length ≤ (c + 1) * t x.length - 1 := by
      have : (c + 1) * t x.length = c * t x.length + t x.length := by
        rw [Nat.add_mul, Nat.one_mul]
      have := ht x.length; omega
    have hp' := evalOut_mono hle (hp x)
    rw [hx] at hp'
    unfold evalOut at hp' ⊢
    have hne : (c + 1) * t x.length ≠ 0 :=
      Nat.mul_ne_zero (by omega) (by have := ht x.length; omega)
    conv => lhs; unfold evalNT
    simp only [hne, ↓reduceDIte]
    cases he : evalNT p x [] ((c + 1) * t x.length - 1) with
    | none => simp [he] at hp'
    | some r => simp [he] at hp' ⊢; exact hp'

/-- `UP(t) ⊆ NTIME(t)`. -/
theorem inUP_subset_inNTIME {t : ℕ → ℕ} {L : Language} (h : InUP t L) : InNTIME t L :=
  let ⟨p, c, hc, _, hs, hcomp⟩ := h
  ⟨p, c, hc, hs, hcomp⟩

/-- `DTIME(t) ⊆ NTIME(t)` for every positive bound `t`. -/
theorem inDTIME_subset_inNTIME {t : ℕ → ℕ} (ht : ∀ n, 1 ≤ t n) {L : Language} (h : InDTIME t L) :
    InNTIME t L :=
  inUP_subset_inNTIME (inDTIME_subset_inUP ht h)

/-- `P ⊆ UP ⊆ NP`. -/
theorem inP_subset_inUPPoly {L : Language} (h : InP L) : InUPPoly L := by
  rcases h with ⟨k, hk, hL⟩
  exact ⟨k, hk, inDTIME_subset_inUP (fun n => by have := add_two_le_pow n hk; omega) hL⟩

/-- `UP ⊆ NP`. -/
theorem inUPPoly_subset_inNP {L : Language} (h : InUPPoly L) : InNP L :=
  let ⟨k, hk, hL⟩ := h
  ⟨k, hk, inUP_subset_inNTIME hL⟩

/-- `P ⊆ NP`. -/
theorem inP_subset_inNP {L : Language} (h : InP L) : InNP L :=
  inUPPoly_subset_inNP (inP_subset_inUPPoly h)

/-- Helper: `(n + 2) ^ k ≤ 2 ^ ((k + 2) * n + 2 * k)`. -/
theorem poly_le_expLinear (k : ℕ) : ∃ c M : ℕ, 1 ≤ c ∧ 0 < M ∧ ∀ n, (n + 2) ^ k ≤ M * 2 ^ (c * n) := by
  refine ⟨k + 1, 2 ^ (2 * k), by omega, Nat.pow_pos (by omega), fun n => ?_⟩
  have h1 : n + 2 ≤ 4 * 2 ^ n := by
    have : n < 2 ^ n := Nat.lt_two_pow_self
    omega
  calc
    (n + 2) ^ k ≤ (4 * 2 ^ n) ^ k := Nat.pow_le_pow_left h1 k
    _ = 4 ^ k * (2 ^ n) ^ k := Nat.mul_pow 4 (2 ^ n) k
    _ = 2 ^ (2 * k) * 2 ^ (n * k) := by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← Nat.pow_mul, ← Nat.pow_mul]
    _ ≤ 2 ^ (2 * k) * 2 ^ ((k + 1) * n) := by
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_right (by omega)
      rw [Nat.mul_comm n k]
      exact Nat.mul_le_mul_right n (by omega)

/-- `NP ⊆ NE`. -/
theorem inNP_subset_inNE {L : Language} (h : InNP L) : InNE L := by
  rcases h with ⟨k, _, hL⟩
  obtain ⟨c, M, hc, hM, hdom⟩ := poly_le_expLinear k
  exact ⟨c, hc, inNTIME_mono M hM hdom hL⟩

/-- `NE ⊆ NEXP`. -/
theorem inNE_subset_inNEXP {L : Language} (h : InNE L) : InNEXP L := by
  rcases h with ⟨c, hc, hL⟩
  refine ⟨c + 1, by omega, inNTIME_mono 1 (by omega) (fun n => ?_) hL⟩
  rw [Nat.one_mul]
  apply Nat.pow_le_pow_right (by omega)
  have h1 : c ≤ (n + 2) ^ c := le_add_two_pow n c
  calc
    c * n ≤ (n + 2) ^ c * (n + 2) := Nat.mul_le_mul h1 (by omega)
    _ = (n + 2) ^ (c + 1) := (Nat.pow_succ _ _).symm

/-- `NP ⊆ NEXP`. -/
theorem inNP_subset_inNEXP {L : Language} (h : InNP L) : InNEXP L :=
  inNE_subset_inNEXP (inNP_subset_inNE h)

/-- Soundness of the universal nondeterministic simulator `univSim`: simulating `decodeProg e`
on `u` with fuel `(fuel - (e + 1)) / (e + 1)` matches `evalNT .univSim (pairNatWord e u) w fuel`. -/
theorem evalNT_univSim_sound (e : ℕ) (u w : Word) {T : ℕ} {b : Bool} {s : ℕ}
    (h : evalNT (decodeProg e) u w T = some (b, s)) :
    evalNT .univSim (pairNatWord e u) w ((e + 1) * (T + 1) + 1) =
      some (b, (e + 1) + (e + 1) * s) := by
  have hne : (e + 1) * (T + 1) + 1 ≠ 0 := by omega
  have hoh : e + 1 < (e + 1) * (T + 1) + 1 := by
    have : e + 1 ≤ (e + 1) * (T + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hdiv_ge : T ≤ ((e + 1) * (T + 1) + 1 - (e + 1)) / (e + 1) := by
    have hsub : (e + 1) * (T + 1) + 1 - (e + 1) = (e + 1) * T + 1 := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [hsub]
    calc
      T = ((e + 1) * T) / (e + 1) := (Nat.mul_div_right T (by omega)).symm
      _ ≤ ((e + 1) * T + 1) / (e + 1) := Nat.div_le_div_right (by omega)
  conv => lhs; unfold evalNT
  simp only [hne, ↓reduceDIte, unpairNatWord_pairNatWord, hoh]
  rw [evalNT_mono (decodeProg e) u w hdiv_ge h]

/-- Deterministic exponential complementation theorem: if `L ∈ InNTIME t` and `t` is
time-constructible, then `!L` belongs to `InDTIME (fun n => 2 ^ (c * t n))` via `detComplement`. -/
theorem inNTIME_compl_in_dtime_exp {t : ℕ → ℕ} (ht : TimeConstructible t) {L : Language}
    (hL : InNTIME t L) :
    ∃ c : ℕ, 1 ≤ c ∧ InDTIME (fun n => 2 ^ (c * t n)) (fun x => !L x) := by
  rcases ht with ⟨cp, c_clk, hcc, hlb, hval, hcost⟩
  rcases hL with ⟨p, c_p, hcp, hsound, hcomp⟩
  refine ⟨2 * c_p + 2, by omega, .detComplement cp c_p p, c_clk + 4, by omega, fun x => ?_⟩
  set n := x.length
  set B := c_p * clockVal cp n
  have hB : B = c_p * t n := by simp [B, hval n]
  have hoh_le : clockCost cp n + 2 ^ (B + 1) * (B + 1) + 1 ≤
      (c_clk + 4) * 2 ^ ((2 * c_p + 2) * t n) := by
    have h1 : clockCost cp n ≤ c_clk * t n := hcost n
    have h2 : t n < 2 ^ ((2 * c_p + 2) * t n) := by
      calc t n < 2 ^ t n := Nat.lt_two_pow_self
        _ ≤ 2 ^ ((2 * c_p + 2) * t n) :=
          Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    have h3 : c_clk * t n ≤ c_clk * 2 ^ ((2 * c_p + 2) * t n) :=
      Nat.mul_le_mul_left c_clk (Nat.le_of_lt h2)
    have h4 : B + 1 < 2 ^ (B + 1) := Nat.lt_two_pow_self
    have h5 : 2 ^ (B + 1) * (B + 1) ≤ 2 ^ (B + 1) * 2 ^ (B + 1) :=
      Nat.mul_le_mul_left _ (Nat.le_of_lt h4)
    have h6 : 2 ^ (B + 1) * 2 ^ (B + 1) = 2 ^ (2 * B + 2) := by
      rw [← Nat.pow_add]; congr 1; omega
    have h7 : 2 * B + 2 ≤ (2 * c_p + 2) * t n := by
      rw [hB]
      have ht1 : 1 ≤ t n := by have := hlb n; omega
      have : (2 * c_p + 2) * t n = 2 * (c_p * t n) + 2 * t n := by
        rw [Nat.add_mul, Nat.mul_assoc]
      omega
    have h8 : 2 ^ (2 * B + 2) ≤ 2 ^ ((2 * c_p + 2) * t n) :=
      Nat.pow_le_pow_right (by omega) h7
    have hpos : 1 ≤ 2 ^ ((2 * c_p + 2) * t n) := Nat.pow_pos (by omega)
    have hexp : (c_clk + 4) * 2 ^ ((2 * c_p + 2) * t n) =
        c_clk * 2 ^ ((2 * c_p + 2) * t n) + 4 * 2 ^ ((2 * c_p + 2) * t n) :=
      Nat.add_mul c_clk 4 _
    omega
  have hne : (c_clk + 4) * 2 ^ ((2 * c_p + 2) * t n) ≠ 0 := by
    have := Nat.pow_pos (a := 2) (n := (2 * c_p + 2) * t n) (by omega)
    omega
  unfold evalOut
  conv => lhs; unfold evalNT
  dsimp only
  simp only [hne, ↓reduceDIte]
  rw [dite_eq_left_iff.mpr (fun h => absurd hoh_le h)]
  simp only [Option.map_some, Option.some.injEq]
  have hacc : (wordsUpTo B).any (fun w' => (evalNT p x w' B).map Prod.fst == some true) = L x := by
    apply Bool.eq_iff_iff.mpr
    have hiff := acceptsIn_iff_any_wordsUpTo p x B
    change (wordsUpTo B).any (fun w' => evalOut p x w' B == some true) = true ↔ L x = true
    rw [← hiff, hB]
    exact inNTIME_acceptsIn_iff hsound hcomp (Nat.le_refl _)
  rw [hacc]

/-- Deterministic exponential simulation of `NTIME(t)`: `NTIME(t) ⊆ DTIME(2^{O(t)})` for every
time-constructible `t`. -/
theorem inNTIME_subset_inDTIME_exp {t : ℕ → ℕ} (ht : TimeConstructible t) {L : Language}
    (hL : InNTIME t L) :
    ∃ c : ℕ, 1 ≤ c ∧ InDTIME (fun n => 2 ^ (c * t n)) L := by
  obtain ⟨c, hc, hcomp⟩ := inNTIME_compl_in_dtime_exp ht hL
  have hdouble := inDTIME_compl (fun n => Nat.pow_pos (by omega)) hcomp
  refine ⟨c, hc, ?_⟩
  have heq : (fun x => !(!L x)) = L := by funext x; simp
  rwa [heq] at hdouble

/-- Concrete 100%-computable Seiferas–Fischer–Meyer (1978) diagonal language for clock `(cp, c_clk)`.
Supported on positive-length unary words `1^n`:
- At interior positions `a_k ≤ n < b_k`, performs the **translational shift step** simulating
  `decodeProg (unmixFst k)` on `1^(n + 1)` within clock `clockVal cp n / (e + 1)`.
- At sparse endpoints `n = b_k`, performs deterministic **endpoint complementation** negating
  acceptance of `decodeProg (unmixFst k)` on `1^(a_k)` within clock `t₂(a_k - 1) / (e + 1)`. -/
def sfmDiagLang (cp : ClockProg) (c_clk : ℕ) (x : Word) : Bool :=
  let n := x.length
  if !isUnaryWord x || n == 0 then false
  else
    let res := findBandClocked cp c_clk n
    let e := unmixFst res.bandIdx
    if res.isEnd then
      let S := res.prevClock / (e + 1)
      !((wordsUpTo S).any (fun w' => evalOut (decodeProg e) (unary res.bandStart) w' S == some true))
    else
      let S := clockVal cp n / (e + 1)
      (wordsUpTo S).any (fun w' => evalOut (decodeProg e) (unary (n + 1)) w' S == some true)

/-- **Upper-Bound Theorem (`sfmDiagLang_inNTIME`):** For any valid clock `(cp, c_clk)` computing
`t₂`, the concrete diagonal language `sfmDiagLang cp c_clk` is decided by `.sfmDiag cp c_clk`
inside `InNTIME t₂` with explicit linear constant `4 * c_clk + 18`. -/
theorem sfmDiagLang_inNTIME {cp : ClockProg} {c_clk : ℕ} {t2 : ℕ → ℕ}
    (hclk : ValidClock cp c_clk t2) :
    InNTIME t2 (sfmDiagLang cp c_clk) := by
  refine ⟨.sfmDiag cp c_clk, 4 * c_clk + 18, by omega, ?_, ?_⟩
  · -- Soundness: if `.sfmDiag cp c_clk` accepts `x` in ANY finite budget `T`, then `sfmDiagLang = true`.
    intro x ⟨T, w, _, hout⟩
    unfold evalOut at hout
    cases T with
    | zero => unfold evalNT at hout; simp at hout
    | succ T' =>
      unfold evalNT at hout
      simp only [Nat.succ_ne_zero, ↓reduceDIte] at hout
      unfold sfmDiagLang
      by_cases hnu : (!isUnaryWord x || x.length == 0) = true
      · simp only [hnu, ↓reduceIte] at hout
        split at hout <;> simp at hout
      · simp only [hnu, Bool.false_eq_true, ↓reduceIte] at hout ⊢
        by_cases hend : (findBandClocked cp c_clk x.length).isEnd = true
        · simp only [hend, ↓reduceIte] at hout ⊢
          split at hout
          · simp only [Option.map_some, Option.some.injEq] at hout
            exact hout
          · simp at hout
        · simp only [hend, Bool.false_eq_true, ↓reduceIte] at hout ⊢
          split at hout
          · split at hout
            · rename_i _ hwle
              simp only [Option.map_some, Option.some.injEq, beq_iff_eq] at hout
              exact List.any_eq_true.mpr ⟨w, (mem_wordsUpTo_iff _ w).mpr hwle,
                beq_iff_eq.mpr hout⟩
            · simp at hout
          · simp at hout
  · -- Time-bounded completeness: every `x ∈ sfmDiagLang` is accepted within `(4 * c_clk + 18) * t₂(|x|)`.
    intro x hx
    unfold sfmDiagLang at hx
    set n := x.length
    by_cases hnu : (!isUnaryWord x || n == 0) = true
    · simp [n, hnu] at hx
    · simp only [n, hnu, Bool.false_eq_true, ↓reduceIte] at hx
      have hn_pos : 1 ≤ n := by
        by_contra h0
        have : n = 0 := by omega
        simp [this] at hnu
      have hspec := findBandClocked_spec hclk hn_pos
      have hlb_n : n + 1 ≤ t2 n := hclk.2.1 n
      have hsteps : (findBandClocked cp c_clk n).stepsUsed ≤ (3 * c_clk + 5) * n + 2 :=
        hspec.2.2.2.2.2
      have hbudget_expand : (4 * c_clk + 18) * t2 n = 4 * (c_clk * t2 n) + 18 * t2 n := by
        rw [Nat.add_mul, Nat.mul_assoc]
      have h3mul : (3 * c_clk + 5) * n ≤ 3 * (c_clk * t2 n) + 5 * t2 n := by
        rw [Nat.add_mul, Nat.mul_assoc]
        have h1 : c_clk * n ≤ c_clk * t2 n := Nat.mul_le_mul_left c_clk (by omega)
        have h2 : 5 * n ≤ 5 * t2 n := Nat.mul_le_mul_left 5 (by omega)
        omega
      have hne_fuel : (4 * c_clk + 18) * t2 n ≠ 0 := by omega
      have hnu_false : (!isUnaryWord x || x.length == 0) = false :=
        Bool.eq_false_iff.mpr hnu
      by_cases hend : (findBandClocked cp c_clk x.length).isEnd = true
      · simp only [hend, ↓reduceIte] at hx
        set res := findBandClocked cp c_clk x.length
        set e := unmixFst res.bandIdx
        set S := res.prevClock / (e + 1)
        set B := 2 ^ (S + 1) * ((e + 1) * (S + 1) + res.bandStart + 2)
        have hB_eq : B = bandBudget cp res.bandIdx := by
          simp only [B, S, e, bandBudget, bandBudgetFrom, hspec.2.2.1, hspec.2.2.2.2.1 hend]
        have hn_eq : n = bandEnd cp res.bandIdx := by
          have := hspec.2.2.2.1
          rw [hend] at this
          exact of_decide_eq_true this.symm
        have hB_lt : B < n := by
          rw [hB_eq, hn_eq]; exact bandBudget_lt_bandEnd cp res.bandIdx
        have hcost_le : n + 1 + res.stepsUsed + B + 1 ≤ (4 * c_clk + 18) * t2 n := by omega
        refine ⟨[], Nat.zero_le _, ?_⟩
        unfold evalOut
        conv => lhs; unfold evalNT
        dsimp only
        have hend' : (findBandClocked cp c_clk x.length).isEnd = true := hend
        simp only [hne_fuel, ↓reduceDIte, hnu_false, Bool.false_eq_true, ↓reduceIte, hend']
        rw [dite_eq_left_iff.mpr (fun h => absurd hcost_le h)]
        simpa [evalOut, res, e, S] using hx
      · simp only [hend, Bool.false_eq_true, ↓reduceIte] at hx
        have hend_false : (findBandClocked cp c_clk x.length).isEnd = false :=
          Bool.eq_false_iff.mpr hend
        set res := findBandClocked cp c_clk x.length
        set e := unmixFst res.bandIdx
        set S := clockVal cp n / (e + 1)
        have hS_mul : (e + 1) * S ≤ t2 n := by
          rw [← hclk.2.2.1 n]; exact Nat.mul_div_le (clockVal cp n) (e + 1)
        have hcc_n : clockCost cp n ≤ c_clk * t2 n := hclk.2.2.2 n
        have hcost_le : n + 1 + res.stepsUsed + clockCost cp n + (e + 1) * S + n + 3 ≤
            (4 * c_clk + 18) * t2 n := by
          omega
        rcases List.any_eq_true.mp hx with ⟨w, hw_mem, hw_acc⟩
        have hw_le_S : w.length ≤ S := (mem_wordsUpTo_iff S w).mp hw_mem
        have hw_le_T : w.length ≤ (4 * c_clk + 18) * t2 n := by
          have : S ≤ (e + 1) * S := Nat.le_mul_of_pos_left S (by omega)
          omega
        refine ⟨w, hw_le_T, ?_⟩
        unfold evalOut
        conv => lhs; unfold evalNT
        dsimp only
        have hend_f' : (findBandClocked cp c_clk x.length).isEnd = false := hend_false
        simp only [hne_fuel, ↓reduceDIte, hnu_false, Bool.false_eq_true, ↓reduceIte, hend_f']
        rw [dite_eq_left_iff.mpr (fun h => absurd hcost_le h),
          ite_eq_left_iff.mpr (fun h => absurd hw_le_S h)]
        simpa [evalOut, res, e, S] using hw_acc

end PNP.SFM78

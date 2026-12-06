/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Dedup
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Qualitative Oracle Access Models and Complexity Classes (Book–Long–Selman 1985 Core)

This module establishes the concrete clocked oracle-computation framework for
Ronald V. Book, Timothy J. Long, and Alan L. Selman,
*"Qualitative relativizations of complexity classes"*,
*Journal of Computer and System Sciences* **30**(3):395–413 (June 1985),
`doi:10.1016/0022-0000(85)90053-4`.

## Architecture

1. **Binary Words, Self-Delimiting Pairing, Word Lists, and Oracle Structure (Sections 1–2):**
   Defines `Word := List Bool`, `Oracle := Word → Bool`, `Lang := Word → Bool`, empty oracle
   `emptyOracle`, pointwise oracle inclusion `oracleSub`, self-delimiting pairing `pairWord` /
   `unpairWord`, self-delimiting word-list encoding `wordListEncode` / `wordListDecode` (with the
   monoid homomorphism `wordListEncode_append`), tally query pools `tallyPool`, and structural
   predicates `IsTally`, `census`, and `IsSparse` (proving `tally_isSparse`).
2. **Concrete Adaptive Query Trees (`QueryTree`, Section 3):**
   Defines finite adaptive Boolean query trees with evaluation `QueryTree.eval`, active query
   traces `QueryTree.pathQueries`, full query support `QueryTree.allQueries`, depth bounds,
   and oracle-agreement invariance (`QueryTree.eval_and_pathQueries_congr`).
3. **Concrete Clocked Oracle Word Programs (`OracleWordProg`, `OracleBoolProg`, Sections 4–5):**
   Defines a concrete countable syntax for deterministic polynomial-time oracle word and Boolean
   programs with Cobham length-capped iteration (`iter`), parallel oracle list mapping
   (`mapOracleList`), environment-passing list mapping (`mapListEnv`) and list quantification
   (`allListEnv`), pool table lookup (`poolLookup`), and polynomial padding (`polyPad`). Provides
   executable semantics (`evalW`, `evalB`), exact step counts (`stepsW`, `stepsB`, `RunsIn`),
   exact query traces (`queriesW`, `queriesB`), computable syntactic polynomial bounds
   (`progBoundsW`, `progBoundsB`, `oracleBoolProg_runsIn_poly`), syntactic positivity
   (`IsPositiveB` with `evalB_mono_of_isPositiveB`), `P`-oracle inlining (`inlineOracleB`),
   syntactic oracle-pool substitution (`substPoolB`), and deterministic query-trace collection
   (`exists_queryCollector`).
4. **Qualitative Relativized Complexity Classes & Operators (Sections 6–7):**
   Defines concrete `NDetOracleMachine`, alternating polynomial-time `AltPolyMachine` (with De
   Morgan complementation), polynomial-time Turing self-reducibility `IsSelfReducible`,
   unrelativized classes (`InP`, `InNP`, `InCoNP`, `InPSPACE`), unrestricted relativized classes
   (`InPRel`, `InNPRel`, `InCoNPRel`, `InPSPACERel`), and qualitative oracle operators
   (`QualBoundedQ`, `QualNonAdaptive`, `QualDetPool`, `QualMonotoneQuery`, `QualSparseOracle`,
   `QualSameOracleOnAccept`) together with non-adaptive, deterministic-pool, query-bounded, and
   monotone relativized complexity classes.
-/

set_option autoImplicit false

namespace PNP.BLS85

/-! ## Section 1: Binary Words, Self-Delimiting Pairing, and Word-List Encoding -/

/-- Binary word over `{false, true}`. -/
abbrev Word := List Bool

/-- Oracle predicate on binary words. -/
abbrev Oracle := Word → Bool

/-- Decision language on binary words. -/
abbrev Lang := Word → Bool

/-- The empty oracle returning `false` on every query word. -/
def emptyOracle : Oracle := fun _ => false

/-- Pointwise Boolean complement of a language. -/
def langCompl (L : Lang) : Lang := fun x => !L x

/-- Double complementation is the identity on Boolean languages. -/
@[simp] theorem langCompl_involutive (L : Lang) : langCompl (langCompl L) = L := by
  funext x
  simp [langCompl]

/-- Pointwise oracle inclusion `A ⊆ B` (`∀ q, A q = true → B q = true`). -/
def oracleSub (A B : Oracle) : Prop :=
  ∀ q : Word, A q = true → B q = true

/-- Reflexivity of `oracleSub`. -/
theorem oracleSub_refl (A : Oracle) : oracleSub A A := fun _ h => h

/-- Transitivity of `oracleSub`. -/
theorem oracleSub_trans {A B C : Oracle} (h1 : oracleSub A B) (h2 : oracleSub B C) :
    oracleSub A C := fun q h => h2 q (h1 q h)

/-- The empty oracle is included in every oracle. -/
theorem emptyOracle_sub (A : Oracle) : oracleSub emptyOracle A := fun _ h => by
  simp [emptyOracle] at h

/-- Self-delimiting unary encoding `1^n 0` of a natural number `n`. -/
def unary (n : Nat) : Word := List.replicate n true ++ [false]

/-- Exact bit-length of `unary n`. -/
@[simp] theorem unary_length (n : Nat) : (unary n).length = n + 1 := by
  simp [unary]

/-- Parses a leading `1^n 0` prefix into `some (n, rest)`, returning `none` if malformed. -/
def parseUnary : Word → Option (Nat × Word)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (parseUnary rest).map fun p => (p.1 + 1, p.2)

/-- `parseUnary` recovers `(n, rest)` from `unary n ++ rest`. -/
@[simp] theorem parseUnary_append (n : Nat) (rest : Word) :
    parseUnary (unary n ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold unary at ih ⊢
    rw [List.replicate_succ, List.cons_append, List.cons_append, parseUnary, ih]
    rfl

/-- Soundness of `parseUnary`: `parseUnary xs = some (n, rest)` forces `xs = unary n ++ rest`. -/
theorem parseUnary_sound : ∀ (xs : Word) (n : Nat) (rest : Word),
    parseUnary xs = some (n, rest) → xs = unary n ++ rest
  | [], _, _, h => by simp [parseUnary] at h
  | false :: rs, n, rest, h => by
    simp [parseUnary] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | true :: rs, n, rest, h => by
    simp only [parseUnary, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨m, r⟩, hm, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    have ih := parseUnary_sound rs m r hm
    simp [unary, List.replicate_succ, ih]

/-- Self-delimiting pairing of two words `x` and `w` as `unary |x| ++ x ++ w`. -/
def pairWord (x w : Word) : Word := unary x.length ++ x ++ w

/-- Parses a self-delimiting `pairWord x w` back into `some (x, w)`. -/
def unpairWord (xs : Word) : Option (Word × Word) :=
  (parseUnary xs).bind fun p =>
    if p.1 ≤ p.2.length then some (p.2.take p.1, p.2.drop p.1) else none

/-- Exact bit-length of `pairWord x w`: `2 * |x| + |w| + 1`. -/
@[simp] theorem pairWord_length (x w : Word) :
    (pairWord x w).length = 2 * x.length + w.length + 1 := by
  simp [pairWord]
  omega

/-- Round-trip law: `unpairWord (pairWord x w) = some (x, w)`. -/
@[simp] theorem unpairWord_pairWord (x w : Word) :
    unpairWord (pairWord x w) = some (x, w) := by
  simp [unpairWord, pairWord, List.append_assoc]

/-- Soundness of `unpairWord`: `unpairWord xs = some (x, w)` forces `xs = pairWord x w`. -/
theorem unpairWord_sound {xs x w : Word} (h : unpairWord xs = some (x, w)) :
    xs = pairWord x w := by
  unfold unpairWord at h
  obtain ⟨⟨n, rest⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hle
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  rw [parseUnary_sound xs n rest hp, pairWord,
    show (rest.take n).length = n by simp [Nat.min_eq_left hle],
    List.append_assoc, List.take_append_drop]

/-- Injectivity of `pairWord` in both coordinates. -/
theorem pairWord_injective {x₁ w₁ x₂ w₂ : Word}
    (h : pairWord x₁ w₁ = pairWord x₂ w₂) : x₁ = x₂ ∧ w₁ = w₂ := by
  have h' := congrArg unpairWord h
  simpa using h'

/-- Strict length decrease on the second component of `unpairWord`. -/
theorem unpairWord_snd_lt {xs x w : Word} (h : unpairWord xs = some (x, w)) :
    w.length < xs.length := by
  rw [unpairWord_sound h, pairWord_length]
  omega

/-- Strict length decrease on the first component of `unpairWord`. -/
theorem unpairWord_fst_lt {xs x w : Word} (h : unpairWord xs = some (x, w)) :
    x.length < xs.length := by
  rw [unpairWord_sound h, pairWord_length]
  omega

/-- Total first projection on paired words, returning `[]` on malformed input. -/
def fstWord (xs : Word) : Word := (unpairWord xs).map Prod.fst |>.getD []

/-- Total second projection on paired words, returning `[]` on malformed input. -/
def sndWord (xs : Word) : Word := (unpairWord xs).map Prod.snd |>.getD []

/-- First projection cancels `pairWord`. -/
@[simp] theorem fstWord_pairWord (x w : Word) : fstWord (pairWord x w) = x := by
  simp [fstWord]

/-- Second projection cancels `pairWord`. -/
@[simp] theorem sndWord_pairWord (x w : Word) : sndWord (pairWord x w) = w := by
  simp [sndWord]

/-- Length of `fstWord xs` never exceeds `xs.length`. -/
theorem fstWord_length_le (xs : Word) : (fstWord xs).length ≤ xs.length := by
  unfold fstWord
  cases h : unpairWord xs with
  | none => simp
  | some p => exact Nat.le_of_lt (unpairWord_fst_lt h)

/-- Length of `sndWord xs` never exceeds `xs.length`. -/
theorem sndWord_length_le (xs : Word) : (sndWord xs).length ≤ xs.length := by
  unfold sndWord
  cases h : unpairWord xs with
  | none => simp
  | some p => exact Nat.le_of_lt (unpairWord_snd_lt h)

/-- Extracts the even-indexed bits `(0, 2, 4, ...)` of a binary word. -/
def evenBits : Word → Word
  | [] => []
  | [b] => [b]
  | b :: _ :: rest => b :: evenBits rest

/-- `evenBits` never increases word length. -/
theorem evenBits_length_le (w : Word) : (evenBits w).length ≤ w.length := by
  induction w using evenBits.induct with
  | case1 => simp [evenBits]
  | case2 b => simp [evenBits]
  | case3 b _ rest ih => simp only [evenBits, List.length_cons]; omega

/-- Interleaves a word with `false` bits at odd positions so `evenBits` recovers it. -/
def interleaveFalse : Word → Word
  | [] => []
  | b :: rest => b :: false :: interleaveFalse rest

/-- Exact length of `interleaveFalse w`: `2 * w.length`. -/
@[simp] theorem interleaveFalse_length (w : Word) :
    (interleaveFalse w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons _ rest ih => simp [interleaveFalse, ih]; omega

/-- `evenBits` is a left inverse to `interleaveFalse`. -/
@[simp] theorem evenBits_interleaveFalse (w : Word) :
    evenBits (interleaveFalse w) = w := by
  induction w with
  | nil => rfl
  | cons b rest ih => simp [interleaveFalse, evenBits, ih]

/-- Self-delimiting encoding of a finite list of words into a single binary word. -/
def wordListEncode : List Word → Word
  | [] => []
  | q :: qs => pairWord q (wordListEncode qs)

/-- `wordListEncode` is a monoid homomorphism from `(List Word, ++)` to `(Word, ++)`. -/
theorem wordListEncode_append (xs ys : List Word) :
    wordListEncode (xs ++ ys) = wordListEncode xs ++ wordListEncode ys := by
  induction xs with
  | nil => rfl
  | cons q rest ih =>
    simp only [List.cons_append, wordListEncode, ih, pairWord, List.append_assoc]

/-- Decodes a `wordListEncode`d binary word back into its list of words. -/
def wordListDecode (xs : Word) : List Word :=
  match h : unpairWord xs with
  | none => []
  | some (q, rest) =>
    have : rest.length < xs.length := unpairWord_snd_lt h
    q :: wordListDecode rest
termination_by xs.length

/-- Round-trip law: `wordListDecode (wordListEncode qs) = qs`. -/
@[simp] theorem wordListDecode_encode (qs : List Word) :
    wordListDecode (wordListEncode qs) = qs := by
  induction qs with
  | nil => simp [wordListEncode, wordListDecode, unpairWord, parseUnary]
  | cons q rest ih =>
    rw [wordListEncode, wordListDecode]
    split
    · rename_i h; simp at h
    · rename_i q' rest' h
      simp only [unpairWord_pairWord, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact congrArg (q :: ·) ih

/-- `wordListDecode` distributes over an appended `wordListEncode` prefix. -/
theorem wordListDecode_encode_append (xs : List Word) (rest : Word) :
    wordListDecode (wordListEncode xs ++ rest) = xs ++ wordListDecode rest := by
  induction xs with
  | nil => simp [wordListEncode]
  | cons q qs ih =>
    have hpair : wordListEncode (q :: qs) ++ rest = pairWord q (wordListEncode qs ++ rest) := by
      simp [wordListEncode, pairWord, List.append_assoc]
    rw [hpair, wordListDecode]
    split
    · rename_i h; simp at h
    · rename_i q' rest' h
      simp only [unpairWord_pairWord, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact congrArg (q :: ·) ih

/-- Length of `wordListDecode xs` never exceeds `xs.length`. -/
theorem wordListDecode_length_le (xs : Word) : (wordListDecode xs).length ≤ xs.length := by
  induction hlen : xs.length using Nat.strong_induction_on generalizing xs with
  | h n ih =>
    rw [wordListDecode]
    split
    · simp
    · rename_i q rest heq
      have hlt : rest.length < xs.length := unpairWord_snd_lt heq
      have hrec := ih rest.length (hlen ▸ hlt) rest rfl
      simp only [List.length_cons]
      omega

/-- Every decoded word in `wordListDecode xs` has length at most `xs.length`. -/
theorem mem_wordListDecode_length_le {xs q : Word} (hq : q ∈ wordListDecode xs) :
    q.length ≤ xs.length := by
  induction hlen : xs.length using Nat.strong_induction_on generalizing xs with
  | h n ih =>
    rw [wordListDecode] at hq
    split at hq
    · simp at hq
    · rename_i q0 rest heq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hmem
      · have h1 := unpairWord_fst_lt heq
        omega
      · have hlt : rest.length < xs.length := unpairWord_snd_lt heq
        have hrec := ih rest.length (hlen ▸ hlt) hmem rfl
        omega

/-- Length of `wordListEncode (wordListDecode xs)` never exceeds `xs.length`. -/
theorem wordListEncode_decode_length_le (xs : Word) :
    (wordListEncode (wordListDecode xs)).length ≤ xs.length := by
  induction hlen : xs.length using Nat.strong_induction_on generalizing xs with
  | h n ih =>
    rw [wordListDecode]
    split
    · simp [wordListEncode]
    · rename_i q rest heq
      have hlt : rest.length < xs.length := unpairWord_snd_lt heq
      have hrec := ih rest.length (hlen ▸ hlt) rest rfl
      have hxs : xs.length = 2 * q.length + rest.length + 1 := by
        rw [unpairWord_sound heq, pairWord_length]
      simp only [wordListEncode, pairWord_length]
      omega

/-- Length upper bound on `wordListEncode qs` when every word in `qs` has length `≤ L`. -/
theorem wordListEncode_length_le (qs : List Word) (L : Nat)
    (h : ∀ q ∈ qs, q.length ≤ L) :
    (wordListEncode qs).length ≤ qs.length * (2 * L + 1) := by
  induction qs with
  | nil => simp [wordListEncode]
  | cons q rest ih =>
    simp only [wordListEncode, pairWord_length, List.length_cons]
    have hq := h q (List.Mem.head _)
    have hr := ih (fun r hr => h r (List.Mem.tail _ hr))
    nlinarith

/-- Lookup of query `q` inside parallel lists `(qs, ans)`, returning `false` if absent. -/
def poolLookupList : List Word → Word → Word → Bool
  | [], _, _ => false
  | _, [], _ => false
  | p :: ps, b :: bs, q => if q == p then b else poolLookupList ps bs q

/-- Soundness of `poolLookupList`: when `ans = qs.map A` and `q ∈ qs`, lookup returns `A q`. -/
theorem poolLookupList_map_eq (A : Oracle) (qs : List Word) {q : Word} (hq : q ∈ qs) :
    poolLookupList qs (qs.map A) q = A q := by
  induction qs with
  | nil => simp at hq
  | cons p ps ih =>
    simp only [List.map_cons, poolLookupList]
    by_cases hqp : q = p
    · subst hqp
      simp
    · simp only [beq_iff_eq, hqp, ↓reduceIte]
      rcases List.mem_cons.mp hq with rfl | hmem
      · exact absurd rfl hqp
      · exact ih hmem

/-- `poolLookupList` returns `false` on any query `q ∉ qs`. -/
theorem poolLookupList_not_mem (qs : List Word) (ans : Word) {q : Word} (hq : q ∉ qs) :
    poolLookupList qs ans q = false := by
  induction qs generalizing ans with
  | nil => simp [poolLookupList]
  | cons p ps ih =>
    cases ans with
    | nil => simp [poolLookupList]
    | cons b bs =>
      have hne : q ≠ p := fun h => hq (h ▸ List.Mem.head _)
      have hnot : q ∉ ps := fun h => hq (List.Mem.tail _ h)
      simp [poolLookupList, hne, ih bs hnot]

/-- Zips three equal-length lists `(qs, ans, certs)` into an encoded list of
`pairWord [b] (pairWord q c)` entries, returning `none` on length mismatch. -/
def zipCertsRaw : List Word → Word → List Word → Option (List Word)
  | [], [], [] => some []
  | q :: qs, b :: bs, c :: cs =>
    (zipCertsRaw qs bs cs).map fun rest => pairWord [b] (pairWord q c) :: rest
  | _, _, _ => none

/-- Total word-level zipper combining encoded query pool, answer bits, and encoded certificates.
Returns `true :: wordListEncode entries` on length match, or `[]` on mismatch. -/
def zipCertWord (poolWord ansWord certsWord : Word) : Word :=
  match zipCertsRaw (wordListDecode poolWord) ansWord (wordListDecode certsWord) with
  | some entries => true :: wordListEncode entries
  | none => []

/-- Length bound on `zipCertsRaw`. -/
theorem zipCertsRaw_length_le (qs : List Word) (bs : Word) (cs : List Word)
    (entries : List Word) (h : zipCertsRaw qs bs cs = some entries) :
    (wordListEncode entries).length ≤
      2 * (wordListEncode qs).length + 2 * (wordListEncode cs).length + 14 * bs.length := by
  induction qs generalizing bs cs entries with
  | nil =>
    cases bs <;> cases cs <;> simp [zipCertsRaw] at h
    subst h
    simp [wordListEncode]
  | cons q qs ih =>
    cases bs with
    | nil => simp [zipCertsRaw] at h
    | cons b bs =>
      cases cs with
      | nil => simp [zipCertsRaw] at h
      | cons c cs =>
        simp only [zipCertsRaw, Option.map_eq_some_iff] at h
        rcases h with ⟨rest, hrest, rfl⟩
        have hih := ih bs cs rest hrest
        simp only [wordListEncode, pairWord_length, List.length_cons, List.length_nil] at hih ⊢
        omega

/-- Exact length bound on `zipCertWord`. -/
theorem zipCertWord_length_le (p a c : Word) :
    (zipCertWord p a c).length ≤ 2 * p.length + 14 * a.length + 2 * c.length + 1 := by
  unfold zipCertWord
  cases h : zipCertsRaw (wordListDecode p) a (wordListDecode c) with
  | none => simp
  | some entries =>
    have h1 := zipCertsRaw_length_le _ _ _ _ h
    have h2 := wordListEncode_decode_length_le p
    have h3 := wordListEncode_decode_length_le c
    simp only [List.length_cons]
    omega

/-- Soundness of `zipCertsRaw`: `all` over zipped entries certifies pointwise agreement with `A`. -/
theorem zipCertsRaw_all_implies_map (A : Oracle) (P : Word → Bool)
    (hP : ∀ b q c, P (pairWord [b] (pairWord q c)) = true → A q = b) :
    ∀ (qs : List Word) (bs : Word) (cs : List Word) (entries : List Word),
      zipCertsRaw qs bs cs = some entries →
      entries.all P = true →
      bs = qs.map A := by
  intro qs
  induction qs with
  | nil =>
    intro bs cs entries h _
    cases bs <;> cases cs <;> simp [zipCertsRaw] at h
    rfl
  | cons q qs ih =>
    intro bs cs entries h hall
    cases bs with
    | nil => simp [zipCertsRaw] at h
    | cons b bs =>
      cases cs with
      | nil => simp [zipCertsRaw] at h
      | cons c cs =>
        simp only [zipCertsRaw, Option.map_eq_some_iff] at h
        rcases h with ⟨rest, hrest, rfl⟩
        simp only [List.all_cons, Bool.and_eq_true] at hall
        have hb : A q = b := hP b q c hall.1
        have htail : bs = qs.map A := ih bs cs rest hrest hall.2
        simp [hb, htail]

/-- Completeness of `zipCertsRaw`: given a certificate per query, `zipCertsRaw` succeeds and all
zipped entries satisfy `P`. -/
theorem zipCertsRaw_of_certs (A : Oracle) (P : Word → Bool)
    (qs cs : List Word) (hlen : cs.length = qs.length)
    (hcert : ∀ (i : Nat) (hi : i < qs.length),
      P (pairWord [A qs[i]] (pairWord qs[i] (cs.getD i []))) = true) :
    ∃ entries : List Word,
      zipCertsRaw qs (qs.map A) cs = some entries ∧ entries.all P = true := by
  induction qs generalizing cs with
  | nil =>
    cases cs with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons _ _ => simp at hlen
  | cons q qs ih =>
    cases cs with
    | nil => simp at hlen
    | cons c cs =>
      have hlen' : cs.length = qs.length := by simpa using hlen
      have h0 : P (pairWord [A q] (pairWord q c)) = true := hcert 0 (by simp)
      obtain ⟨rest, hrest, hall⟩ := ih cs hlen' (fun i hi => by
        exact hcert (i + 1) (Nat.succ_lt_succ hi))
      refine ⟨pairWord [A q] (pairWord q c) :: rest, ?_, ?_⟩
      · simp [zipCertsRaw, hrest]
      · simp [h0, hall]

/-! ## Section 2: Exact Length Enumeration, Tally Languages, and Sparse Oracles -/

/-- Exhaustive list of all binary words of exact length `n`. -/
def wordsOfLen : Nat → List Word
  | 0 => [[]]
  | n + 1 => (wordsOfLen n).map (false :: ·) ++ (wordsOfLen n).map (true :: ·)

/-- `wordsOfLen n` has exact cardinality `2 ^ n`. -/
@[simp] theorem wordsOfLen_length (n : Nat) : (wordsOfLen n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [wordsOfLen, ih, Nat.pow_succ, Nat.mul_two]

/-- Membership in `wordsOfLen n` characterizes exact length `n`. -/
@[simp] theorem mem_wordsOfLen_iff {n : Nat} {w : Word} :
    w ∈ wordsOfLen n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [wordsOfLen]
  | succ n ih =>
    cases w with
    | nil => simp [wordsOfLen]
    | cons b bs =>
      cases b <;> simp [wordsOfLen, ih]

/-- `wordsOfLen n` contains no duplicates. -/
theorem wordsOfLen_nodup (n : Nat) : (wordsOfLen n).Nodup := by
  induction n with
  | zero => simp [wordsOfLen]
  | succ n ih =>
    unfold wordsOfLen
    rw [List.nodup_append]
    refine ⟨ih.map (fun _ _ h => (List.cons.inj h).2),
      ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    intro x hx y hy hxy
    subst hxy
    simp only [List.mem_map] at hx hy
    rcases hx with ⟨_, _, rfl⟩
    rcases hy with ⟨_, _, h⟩
    cases h

/-- Exhaustive list of all binary words of length at most `m`. -/
def wordsUpTo : Nat → List Word
  | 0 => wordsOfLen 0
  | m + 1 => wordsUpTo m ++ wordsOfLen (m + 1)

/-- Membership in `wordsUpTo m` characterizes length `≤ m`. -/
@[simp] theorem mem_wordsUpTo_iff {m : Nat} {w : Word} :
    w ∈ wordsUpTo m ↔ w.length ≤ m := by
  induction m with
  | zero => simp [wordsUpTo]
  | succ m ih =>
    simp only [wordsUpTo, List.mem_append, ih, mem_wordsOfLen_iff]
    omega

/-- Deterministically generated list of all tally words `1^0, 1^1, ..., 1^m`. -/
def tallyPool : Nat → List Word
  | 0 => [[]]
  | m + 1 => List.replicate (m + 1) true :: tallyPool m

/-- Membership in `tallyPool m` characterizes tally words of length `≤ m`. -/
theorem mem_tallyPool_iff {m : Nat} {w : Word} :
    w ∈ tallyPool m ↔ w.all (· == true) = true ∧ w.length ≤ m := by
  induction m with
  | zero =>
    simp only [tallyPool, List.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨_, rfl⟩; rfl
  | succ m ih =>
    simp only [tallyPool, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨hall, hle⟩)
      · exact ⟨by simp, by simp⟩
      · exact ⟨hall, Nat.le_succ_of_le hle⟩
    · rintro ⟨hall, hle⟩
      by_cases heq : w.length = m + 1
      · left
        apply List.eq_replicate_iff.mpr
        refine ⟨heq, ?_⟩
        intro b hb
        have := List.all_eq_true.mp hall b hb
        simpa using this
      · right
        exact ⟨hall, by omega⟩

/-- Length bound on `wordListEncode (tallyPool m)`. -/
theorem wordListEncode_tallyPool_length_le (m : Nat) :
    (wordListEncode (tallyPool m)).length ≤ (m + 1) * (2 * m + 1) := by
  induction m with
  | zero => simp [tallyPool, wordListEncode, pairWord]
  | succ m ih =>
    simp only [tallyPool, wordListEncode, pairWord_length, List.length_replicate]
    nlinarith

/-- A language/oracle `L` is tally if every accepted word consists solely of `true` bits (`1^*`). -/
def IsTally (L : Lang) : Prop :=
  ∀ x : Word, L x = true → x.all (· == true) = true

/-- Slice census of a language `L` at input length `n`: `|L ∩ {0,1}^n|`. -/
def census (L : Lang) (n : Nat) : Nat :=
  ((wordsOfLen n).filter L).length

/-- A language/oracle `L` is sparse if its slice census is polynomially bounded in `n`. -/
def IsSparse (L : Lang) : Prop :=
  ∃ c k : Nat, ∀ n : Nat, census L n ≤ c * (n + 1) ^ k

/-- Every tally language has slice census at most `1` at every length `n`. -/
theorem census_le_one_of_isTally {T : Lang} (hT : IsTally T) (n : Nat) :
    census T n ≤ 1 := by
  unfold census
  have hsub : ∀ w ∈ (wordsOfLen n).filter T, w = List.replicate n true := by
    intro w hw
    simp only [List.mem_filter, mem_wordsOfLen_iff] at hw
    apply List.eq_replicate_iff.mpr
    refine ⟨hw.1, fun b hb => ?_⟩
    have := List.all_eq_true.mp (hT w hw.2) b hb
    simpa using this
  have hnd : ((wordsOfLen n).filter T).Nodup := (wordsOfLen_nodup n).filter T
  cases h : (wordsOfLen n).filter T with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => simp
    | cons b tail =>
      have ha : a = List.replicate n true := hsub a (by rw [h]; exact List.Mem.head _)
      have hb : b = List.replicate n true :=
        hsub b (by rw [h]; exact List.Mem.tail _ (List.Mem.head _))
      rw [h] at hnd
      have hne : a ≠ b := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ List.Mem.head _)
      exact absurd (ha.trans hb.symm) hne

/-- Every tally language is sparse (`TALLY ⊆ SPARSE`). -/
theorem tally_isSparse {T : Lang} (hT : IsTally T) : IsSparse T :=
  ⟨1, 0, fun n => by simpa using census_le_one_of_isTally hT n⟩

/-- The empty oracle is tally. -/
theorem emptyOracle_isTally : IsTally emptyOracle := fun _ h => by simp [emptyOracle] at h

/-- The empty oracle is sparse. -/
theorem emptyOracle_isSparse : IsSparse emptyOracle := tally_isSparse emptyOracle_isTally

/-- On a tally oracle `T`, `poolLookupList (tallyPool m) ((tallyPool m).map T) q = T q` for
EVERY query `q` of length `≤ m` (both tally and non-tally). -/
theorem poolLookupList_tallyPool_eq {T : Oracle} (hT : IsTally T) {m : Nat} {q : Word}
    (hlen : q.length ≤ m) :
    poolLookupList (tallyPool m) ((tallyPool m).map T) q = T q := by
  by_cases hmem : q ∈ tallyPool m
  · exact poolLookupList_map_eq T (tallyPool m) hmem
  · rw [poolLookupList_not_mem (tallyPool m) ((tallyPool m).map T) hmem]
    cases hTq : T q with
    | false => rfl
    | true =>
      exfalso
      exact hmem (mem_tallyPool_iff.mpr ⟨hT q hTq, hlen⟩)

/-! ## Section 3: Concrete Adaptive Oracle Query Trees (`QueryTree`) -/

/-- Concrete finite deterministic adaptive Boolean query tree.
Each `.query q lo hi` node queries oracle `A` on `q`, branching to `hi` if `A q = true` and `lo`
if `A q = false`. -/
inductive QueryTree : Type where
  | leaf : Bool → QueryTree
  | query : Word → QueryTree → QueryTree → QueryTree
  deriving DecidableEq

namespace QueryTree

/-- Evaluates a `QueryTree` relative to oracle `A`. -/
def eval (A : Oracle) : QueryTree → Bool
  | .leaf b => b
  | .query q lo hi => if A q then hi.eval A else lo.eval A

/-- Exact list of oracle queries issued along the active path of `t` under oracle `A`. -/
def pathQueries (A : Oracle) : QueryTree → List Word
  | .leaf _ => []
  | .query q lo hi => q :: (if A q then hi.pathQueries A else lo.pathQueries A)

/-- List of all oracle query strings appearing anywhere in the tree `t`. -/
def allQueries : QueryTree → List Word
  | .leaf _ => []
  | .query q lo hi => q :: (lo.allQueries ++ hi.allQueries)

/-- Maximum query depth of a `QueryTree`. -/
def depth : QueryTree → Nat
  | .leaf _ => 0
  | .query _ lo hi => 1 + max lo.depth hi.depth

/-- Every active query along `pathQueries A` appears in `allQueries`. -/
theorem mem_allQueries_of_mem_pathQueries (A : Oracle) (t : QueryTree) {q : Word}
    (hq : q ∈ t.pathQueries A) : q ∈ t.allQueries := by
  induction t with
  | leaf _ => simp [pathQueries] at hq
  | query q0 lo hi ihlo ihhi =>
    simp only [pathQueries, List.mem_cons] at hq
    simp only [allQueries, List.mem_cons, List.mem_append]
    rcases hq with rfl | htail
    · exact Or.inl rfl
    · split_ifs at htail
      · exact Or.inr (Or.inr (ihhi htail))
      · exact Or.inr (Or.inl (ihlo htail))

/-- Number of active queries along any path never exceeds `depth`. -/
theorem pathQueries_length_le_depth (A : Oracle) (t : QueryTree) :
    (t.pathQueries A).length ≤ t.depth := by
  induction t with
  | leaf _ => simp [pathQueries, depth]
  | query q lo hi ihlo ihhi =>
    simp only [pathQueries, depth, List.length_cons]
    split_ifs <;> omega

/-- Oracle-agreement invariance: if `A'` agrees with `A` on all active queries of `t` under `A`,
then `t.eval A' = t.eval A` and `t.pathQueries A' = t.pathQueries A`. -/
theorem eval_and_pathQueries_congr {A A' : Oracle} (t : QueryTree)
    (hagree : ∀ q ∈ t.pathQueries A, A' q = A q) :
    t.eval A' = t.eval A ∧ t.pathQueries A' = t.pathQueries A := by
  induction t with
  | leaf _ => simp [eval, pathQueries]
  | query q lo hi ihlo ihhi =>
    have hq : A' q = A q := hagree q (by simp [pathQueries])
    cases hAq : A q
    · have htail : ∀ q' ∈ lo.pathQueries A, A' q' = A q' :=
        fun q' hq' => hagree q' (by simp [pathQueries, hAq, hq'])
      obtain ⟨he, hp⟩ := ihlo htail
      simp [eval, pathQueries, hq, hAq, he, hp]
    · have htail : ∀ q' ∈ hi.pathQueries A, A' q' = A q' :=
        fun q' hq' => hagree q' (by simp [pathQueries, hAq, hq'])
      obtain ⟨he, hp⟩ := ihhi htail
      simp [eval, pathQueries, hq, hAq, he, hp]

/-- Semantic monotonicity of a `QueryTree`: increasing the oracle preserves acceptance. -/
def IsMonotone (t : QueryTree) : Prop :=
  ∀ A B : Oracle, oracleSub A B → t.eval A = true → t.eval B = true

/-- Sequentially composes a tree `t` with two continuation trees depending on `t`'s output. -/
def bind (t : QueryTree) (onFalse onTrue : QueryTree) : QueryTree :=
  match t with
  | .leaf false => onFalse
  | .leaf true => onTrue
  | .query q lo hi => .query q (lo.bind onFalse onTrue) (hi.bind onFalse onTrue)

/-- Evaluation law for `QueryTree.bind`. -/
theorem eval_bind (A : Oracle) (t onFalse onTrue : QueryTree) :
    (t.bind onFalse onTrue).eval A =
      if t.eval A then onTrue.eval A else onFalse.eval A := by
  induction t with
  | leaf b => cases b <;> rfl
  | query q lo hi ihlo ihhi =>
    simp only [bind, eval]
    by_cases hAq : A q = true <;> simp [hAq, ihlo, ihhi]

/-- Active query trace law for `QueryTree.bind`. -/
theorem pathQueries_bind (A : Oracle) (t onFalse onTrue : QueryTree) :
    (t.bind onFalse onTrue).pathQueries A =
      t.pathQueries A ++ (if t.eval A then onTrue.pathQueries A else onFalse.pathQueries A) := by
  induction t with
  | leaf b => cases b <;> simp [bind, eval, pathQueries]
  | query q lo hi ihlo ihhi =>
    simp only [bind, eval, pathQueries]
    by_cases hAq : A q = true <;> simp [hAq, ihlo, ihhi]

end QueryTree

/-! ## Section 4: Concrete Clocked Oracle Word and Boolean Programs -/

/-- Bounded length-capped Cobham iteration loop: executes `f` for `n` iterations, truncating each
intermediate state to length `capLen`. -/
def iterLoop : Nat → Nat → (Word → Word) → Word → Word
  | 0, _, _, acc => acc
  | n + 1, capLen, f, acc => iterLoop n capLen f ((f acc).take capLen)

/-- Step-counting companion to `iterLoop`. -/
def iterLoopSteps : Nat → Nat → (Word → Word) → (Word → Nat) → Word → Nat
  | 0, _, _, _, _ => 1
  | n + 1, capLen, f, s, acc =>
    s acc + capLen + 1 + iterLoopSteps n capLen f s ((f acc).take capLen)

/-- Query-logging companion to `iterLoop`. -/
def iterLoopQueries : Nat → Nat → (Word → Word) → (Word → List Word) → Word → List Word
  | 0, _, _, _, _ => []
  | n + 1, capLen, f, qf, acc =>
    qf acc ++ iterLoopQueries n capLen f qf ((f acc).take capLen)

/-- Output length bound of `iterLoop`: bounded by `max acc.length capLen`. -/
theorem iterLoop_length_le (n capLen : Nat) (f : Word → Word) (acc : Word) :
    (iterLoop n capLen f acc).length ≤ max acc.length capLen := by
  induction n generalizing acc with
  | zero => exact Nat.le_max_left _ _
  | succ n ih =>
    simp only [iterLoop]
    have h1 := ih ((f acc).take capLen)
    have h2 : ((f acc).take capLen).length ≤ capLen := by simp
    omega

/-- Step bound of `iterLoopSteps` given a uniform step bound `S` on states of length `≤ B`. -/
theorem iterLoopSteps_le (n capLen B S : Nat) (f : Word → Word) (s : Word → Nat)
    (hcap : capLen ≤ B) (hs : ∀ u, u.length ≤ B → s u ≤ S)
    (acc : Word) (hacc : acc.length ≤ B) :
    iterLoopSteps n capLen f s acc ≤ n * (S + capLen + 1) + 1 := by
  induction n generalizing acc with
  | zero => simp [iterLoopSteps]
  | succ n ih =>
    simp only [iterLoopSteps]
    have hstep : s acc ≤ S := hs acc hacc
    have hnext : ((f acc).take capLen).length ≤ B := Nat.le_trans (by simp) hcap
    have hih := ih ((f acc).take capLen) hnext
    have hmul : (n + 1) * (S + capLen + 1) = n * (S + capLen + 1) + (S + capLen + 1) := by ring
    omega

/-- Query-count bound of `iterLoopQueries` given a uniform query bound `Q` on states `≤ B`. -/
theorem iterLoopQueries_length_le (n capLen B Q : Nat) (f : Word → Word) (qf : Word → List Word)
    (hcap : capLen ≤ B) (hq : ∀ u, u.length ≤ B → (qf u).length ≤ Q)
    (acc : Word) (hacc : acc.length ≤ B) :
    (iterLoopQueries n capLen f qf acc).length ≤ n * Q := by
  induction n generalizing acc with
  | zero => simp [iterLoopQueries]
  | succ n ih =>
    simp only [iterLoopQueries, List.length_append]
    have hstep : (qf acc).length ≤ Q := hq acc hacc
    have hnext : ((f acc).take capLen).length ≤ B := Nat.le_trans (by simp) hcap
    have hih := ih ((f acc).take capLen) hnext
    have hmul : (n + 1) * Q = n * Q + Q := by ring
    omega

/-- Query-length bound of `iterLoopQueries` given a uniform max query length `L` on states `≤ B`. -/
theorem iterLoopQueries_mem_length_le (n capLen B L : Nat) (f : Word → Word)
    (qf : Word → List Word)
    (hcap : capLen ≤ B) (hl : ∀ u, u.length ≤ B → ∀ q ∈ qf u, q.length ≤ L)
    (acc : Word) (hacc : acc.length ≤ B) :
    ∀ q ∈ iterLoopQueries n capLen f qf acc, q.length ≤ L := by
  induction n generalizing acc with
  | zero => simp [iterLoopQueries]
  | succ n ih =>
    intro q hmem
    simp only [iterLoopQueries, List.mem_append] at hmem
    rcases hmem with h1 | h2
    · exact hl acc hacc q h1
    · exact ih ((f acc).take capLen) (Nat.le_trans (by simp) hcap) q h2

mutual
  /-- Concrete countable syntax of clocked polynomial-time oracle word programs. -/
  inductive OracleWordProg : Type where
    | id : OracleWordProg
    | const : Word → OracleWordProg
    | fst : OracleWordProg → OracleWordProg
    | snd : OracleWordProg → OracleWordProg
    | pair : OracleWordProg → OracleWordProg → OracleWordProg
    | cons : Bool → OracleWordProg → OracleWordProg
    | tail : OracleWordProg → OracleWordProg
    | evenBits : OracleWordProg → OracleWordProg
    | append : OracleWordProg → OracleWordProg → OracleWordProg
    | takeLen : OracleWordProg → OracleWordProg → OracleWordProg
    | normList : OracleWordProg → OracleWordProg
    | polyPad : Nat → Nat → OracleWordProg → OracleWordProg
    | tallyPoolEnc : Nat → Nat → OracleWordProg → OracleWordProg
    | zipCerts : OracleWordProg → OracleWordProg → OracleWordProg → OracleWordProg
    | ite : OracleBoolProg → OracleWordProg → OracleWordProg → OracleWordProg
    | comp : OracleWordProg → OracleWordProg → OracleWordProg
    | iter : OracleWordProg → OracleWordProg → OracleWordProg → OracleWordProg → OracleWordProg
    | mapOracleList : OracleWordProg → OracleWordProg
    | mapListEnv : OracleBoolProg → OracleWordProg → OracleWordProg → OracleWordProg
    deriving DecidableEq

  /-- Concrete countable syntax of clocked polynomial-time oracle Boolean programs. -/
  inductive OracleBoolProg : Type where
    | bConst : Bool → OracleBoolProg
    | bNot : OracleBoolProg → OracleBoolProg
    | bAnd : OracleBoolProg → OracleBoolProg → OracleBoolProg
    | bOr : OracleBoolProg → OracleBoolProg → OracleBoolProg
    | bIte : OracleBoolProg → OracleBoolProg → OracleBoolProg → OracleBoolProg
    | headIsTrue : OracleWordProg → OracleBoolProg
    | isEmpty : OracleWordProg → OracleBoolProg
    | isTally : OracleWordProg → OracleBoolProg
    | eqWord : OracleWordProg → OracleWordProg → OracleBoolProg
    | leLen : OracleWordProg → OracleWordProg → OracleBoolProg
    | poolLookup : OracleWordProg → OracleWordProg → OracleWordProg → OracleBoolProg
    | allListEnv : OracleBoolProg → OracleWordProg → OracleWordProg → OracleBoolProg
    | query : OracleWordProg → OracleBoolProg
    | bComp : OracleBoolProg → OracleWordProg → OracleBoolProg
    deriving DecidableEq
end

mutual
  /-- Executable denotational semantics of `OracleWordProg` relative to oracle `A`. -/
  def evalW (A : Oracle) : OracleWordProg → Word → Word
    | .id, x => x
    | .const w, _ => w
    | .fst e, x => fstWord (evalW A e x)
    | .snd e, x => sndWord (evalW A e x)
    | .pair e₁ e₂, x => pairWord (evalW A e₁ x) (evalW A e₂ x)
    | .cons b e, x => b :: evalW A e x
    | .tail e, x => (evalW A e x).tail
    | .evenBits e, x => evenBits (evalW A e x)
    | .append e₁ e₂, x => evalW A e₁ x ++ evalW A e₂ x
    | .takeLen e₁ e₂, x => (evalW A e₁ x).take (evalW A e₂ x).length
    | .normList e, x => wordListEncode (wordListDecode (evalW A e x))
    | .polyPad c k e, x => List.replicate (c * ((evalW A e x).length + 1) ^ k) true
    | .tallyPoolEnc c k e, x => wordListEncode (tallyPool (c * ((evalW A e x).length + 1) ^ k))
    | .zipCerts ep ea ec, x => zipCertWord (evalW A ep x) (evalW A ea x) (evalW A ec x)
    | .ite c t f, x => if evalB A c x then evalW A t x else evalW A f x
    | .comp f g, x => evalW A f (evalW A g x)
    | .iter cnt base cap step, x =>
      iterLoop (evalW A cnt x).length (evalW A cap x).length
        (fun acc => evalW A step (pairWord x acc)) (evalW A base x)
    | .mapOracleList g, x => (wordListDecode (evalW A g x)).map A
    | .mapListEnv p env g, x =>
      let ev := evalW A env x
      (wordListDecode (evalW A g x)).map (fun q => evalB A p (pairWord ev q))

  /-- Executable denotational semantics of `OracleBoolProg` relative to oracle `A`. -/
  def evalB (A : Oracle) : OracleBoolProg → Word → Bool
    | .bConst b, _ => b
    | .bNot p, x => !evalB A p x
    | .bAnd p q, x => evalB A p x && evalB A q x
    | .bOr p q, x => evalB A p x || evalB A q x
    | .bIte c t f, x => if evalB A c x then evalB A t x else evalB A f x
    | .headIsTrue e, x => (evalW A e x).headD false
    | .isEmpty e, x => (evalW A e x).isEmpty
    | .isTally e, x => (evalW A e x).all (· == true)
    | .eqWord e₁ e₂, x => evalW A e₁ x == evalW A e₂ x
    | .leLen e₁ e₂, x => decide ((evalW A e₁ x).length ≤ (evalW A e₂ x).length)
    | .poolLookup ep ea eq, x =>
      poolLookupList (wordListDecode (evalW A ep x)) (evalW A ea x) (evalW A eq x)
    | .allListEnv p env g, x =>
      let ev := evalW A env x
      (wordListDecode (evalW A g x)).all (fun q => evalB A p (pairWord ev q))
    | .query e, x => A (evalW A e x)
    | .bComp p g, x => evalB A p (evalW A g x)
end

mutual
  /-- Exact step-count cost model for `OracleWordProg` relative to oracle `A`. -/
  def stepsW (A : Oracle) : OracleWordProg → Word → Nat
    | .id, x => x.length + 1
    | .const w, _ => w.length + 1
    | .fst e, x => stepsW A e x + (evalW A e x).length + 1
    | .snd e, x => stepsW A e x + (evalW A e x).length + 1
    | .pair e₁ e₂, x =>
      stepsW A e₁ x + stepsW A e₂ x + 2 * (evalW A e₁ x).length + (evalW A e₂ x).length + 2
    | .cons _ e, x => stepsW A e x + 1
    | .tail e, x => stepsW A e x + 1
    | .evenBits e, x => stepsW A e x + (evalW A e x).length + 1
    | .append e₁ e₂, x =>
      stepsW A e₁ x + stepsW A e₂ x + (evalW A e₁ x).length + (evalW A e₂ x).length + 1
    | .takeLen e₁ e₂, x => stepsW A e₁ x + stepsW A e₂ x + (evalW A e₂ x).length + 1
    | .normList e, x => stepsW A e x + (evalW A e x).length + 1
    | .polyPad c k e, x => stepsW A e x + c * ((evalW A e x).length + 1) ^ k + 1
    | .tallyPoolEnc c k e, x =>
      let m := c * ((evalW A e x).length + 1) ^ k
      stepsW A e x + (m + 1) * (2 * m + 1) + 1
    | .zipCerts ep ea ec, x =>
      stepsW A ep x + stepsW A ea x + stepsW A ec x +
        2 * (evalW A ep x).length + 14 * (evalW A ea x).length + 2 * (evalW A ec x).length + 2
    | .ite c t f, x =>
      stepsB A c x + (if evalB A c x then stepsW A t x else stepsW A f x) + 1
    | .comp f g, x => stepsW A g x + stepsW A f (evalW A g x) + 1
    | .iter cnt base cap step, x =>
      stepsW A cnt x + stepsW A base x + stepsW A cap x +
        iterLoopSteps (evalW A cnt x).length (evalW A cap x).length
          (fun acc => evalW A step (pairWord x acc))
          (fun acc => stepsW A step (pairWord x acc))
          (evalW A base x)
    | .mapOracleList g, x => stepsW A g x + (evalW A g x).length + 1
    | .mapListEnv p env g, x =>
      let ev := evalW A env x
      stepsW A env x + stepsW A g x +
        ((wordListDecode (evalW A g x)).map (fun q => stepsB A p (pairWord ev q) + 1)).sum + 1

  /-- Exact step-count cost model for `OracleBoolProg` relative to oracle `A`. -/
  def stepsB (A : Oracle) : OracleBoolProg → Word → Nat
    | .bConst _, _ => 1
    | .bNot p, x => stepsB A p x + 1
    | .bAnd p q, x => stepsB A p x + stepsB A q x + 1
    | .bOr p q, x => stepsB A p x + stepsB A q x + 1
    | .bIte c t f, x =>
      stepsB A c x + (if evalB A c x then stepsB A t x else stepsB A f x) + 1
    | .headIsTrue e, x => stepsW A e x + 1
    | .isEmpty e, x => stepsW A e x + 1
    | .isTally e, x => stepsW A e x + (evalW A e x).length + 1
    | .eqWord e₁ e₂, x =>
      stepsW A e₁ x + stepsW A e₂ x + (evalW A e₁ x).length + (evalW A e₂ x).length + 1
    | .leLen e₁ e₂, x =>
      stepsW A e₁ x + stepsW A e₂ x + (evalW A e₁ x).length + (evalW A e₂ x).length + 1
    | .poolLookup ep ea eq, x =>
      stepsW A ep x + stepsW A ea x + stepsW A eq x +
        (evalW A ep x).length + (evalW A eq x).length + 1
    | .allListEnv p env g, x =>
      let ev := evalW A env x
      stepsW A env x + stepsW A g x +
        ((wordListDecode (evalW A g x)).map (fun q => stepsB A p (pairWord ev q) + 1)).sum + 1
    | .query e, x => stepsW A e x + (evalW A e x).length + 1
    | .bComp p g, x => stepsW A g x + stepsB A p (evalW A g x) + 1
end

mutual
  /-- Exact ordered list of oracle queries issued by `OracleWordProg` on input `x` under `A`. -/
  def queriesW (A : Oracle) : OracleWordProg → Word → List Word
    | .id, _ => []
    | .const _, _ => []
    | .fst e, x => queriesW A e x
    | .snd e, x => queriesW A e x
    | .pair e₁ e₂, x => queriesW A e₁ x ++ queriesW A e₂ x
    | .cons _ e, x => queriesW A e x
    | .tail e, x => queriesW A e x
    | .evenBits e, x => queriesW A e x
    | .append e₁ e₂, x => queriesW A e₁ x ++ queriesW A e₂ x
    | .takeLen e₁ e₂, x => queriesW A e₁ x ++ queriesW A e₂ x
    | .normList e, x => queriesW A e x
    | .polyPad _ _ e, x => queriesW A e x
    | .tallyPoolEnc _ _ e, x => queriesW A e x
    | .zipCerts ep ea ec, x => queriesW A ep x ++ queriesW A ea x ++ queriesW A ec x
    | .ite c t f, x =>
      queriesB A c x ++ (if evalB A c x then queriesW A t x else queriesW A f x)
    | .comp f g, x => queriesW A g x ++ queriesW A f (evalW A g x)
    | .iter cnt base cap step, x =>
      queriesW A cnt x ++ queriesW A base x ++ queriesW A cap x ++
        iterLoopQueries (evalW A cnt x).length (evalW A cap x).length
          (fun acc => evalW A step (pairWord x acc))
          (fun acc => queriesW A step (pairWord x acc))
          (evalW A base x)
    | .mapOracleList g, x => queriesW A g x ++ wordListDecode (evalW A g x)
    | .mapListEnv p env g, x =>
      let ev := evalW A env x
      queriesW A env x ++ queriesW A g x ++
        (wordListDecode (evalW A g x)).flatMap (fun q => queriesB A p (pairWord ev q))

  /-- Exact ordered list of oracle queries issued by `OracleBoolProg` on input `x` under `A`. -/
  def queriesB (A : Oracle) : OracleBoolProg → Word → List Word
    | .bConst _, _ => []
    | .bNot p, x => queriesB A p x
    | .bAnd p q, x => queriesB A p x ++ queriesB A q x
    | .bOr p q, x => queriesB A p x ++ queriesB A q x
    | .bIte c t f, x =>
      queriesB A c x ++ (if evalB A c x then queriesB A t x else queriesB A f x)
    | .headIsTrue e, x => queriesW A e x
    | .isEmpty e, x => queriesW A e x
    | .isTally e, x => queriesW A e x
    | .eqWord e₁ e₂, x => queriesW A e₁ x ++ queriesW A e₂ x
    | .leLen e₁ e₂, x => queriesW A e₁ x ++ queriesW A e₂ x
    | .poolLookup ep ea eq, x => queriesW A ep x ++ queriesW A ea x ++ queriesW A eq x
    | .allListEnv p env g, x =>
      let ev := evalW A env x
      queriesW A env x ++ queriesW A g x ++
        (wordListDecode (evalW A g x)).flatMap (fun q => queriesB A p (pairWord ev q))
    | .query e, x => queriesW A e x ++ [evalW A e x]
    | .bComp p g, x => queriesW A g x ++ queriesB A p (evalW A g x)
end

/-- Explicit time-boundedness predicate: `p` runs on every input `x` in at most `T |x|` steps. -/
def RunsIn (p : OracleBoolProg) (A : Oracle) (T : Nat → Nat) : Prop :=
  ∀ x : Word, stepsB A p x ≤ T x.length

mutual
  /-- Syntactic oracle-freeness predicate for `OracleWordProg`. -/
  def IsOracleFreeW : OracleWordProg → Bool
    | .id => true
    | .const _ => true
    | .fst e => IsOracleFreeW e
    | .snd e => IsOracleFreeW e
    | .pair e₁ e₂ => IsOracleFreeW e₁ && IsOracleFreeW e₂
    | .cons _ e => IsOracleFreeW e
    | .tail e => IsOracleFreeW e
    | .evenBits e => IsOracleFreeW e
    | .append e₁ e₂ => IsOracleFreeW e₁ && IsOracleFreeW e₂
    | .takeLen e₁ e₂ => IsOracleFreeW e₁ && IsOracleFreeW e₂
    | .normList e => IsOracleFreeW e
    | .polyPad _ _ e => IsOracleFreeW e
    | .tallyPoolEnc _ _ e => IsOracleFreeW e
    | .zipCerts ep ea ec => IsOracleFreeW ep && IsOracleFreeW ea && IsOracleFreeW ec
    | .ite c t f => IsOracleFreeB c && IsOracleFreeW t && IsOracleFreeW f
    | .comp f g => IsOracleFreeW f && IsOracleFreeW g
    | .iter cnt base cap step =>
      IsOracleFreeW cnt && IsOracleFreeW base && IsOracleFreeW cap && IsOracleFreeW step
    | .mapOracleList _ => false
    | .mapListEnv p env g => IsOracleFreeB p && IsOracleFreeW env && IsOracleFreeW g

  /-- Syntactic oracle-freeness predicate for `OracleBoolProg`. -/
  def IsOracleFreeB : OracleBoolProg → Bool
    | .bConst _ => true
    | .bNot p => IsOracleFreeB p
    | .bAnd p q => IsOracleFreeB p && IsOracleFreeB q
    | .bOr p q => IsOracleFreeB p && IsOracleFreeB q
    | .bIte c t f => IsOracleFreeB c && IsOracleFreeB t && IsOracleFreeB f
    | .headIsTrue e => IsOracleFreeW e
    | .isEmpty e => IsOracleFreeW e
    | .isTally e => IsOracleFreeW e
    | .eqWord e₁ e₂ => IsOracleFreeW e₁ && IsOracleFreeW e₂
    | .leLen e₁ e₂ => IsOracleFreeW e₁ && IsOracleFreeW e₂
    | .poolLookup ep ea eq => IsOracleFreeW ep && IsOracleFreeW ea && IsOracleFreeW eq
    | .allListEnv p env g => IsOracleFreeB p && IsOracleFreeW env && IsOracleFreeW g
    | .query _ => false
    | .bComp p g => IsOracleFreeB p && IsOracleFreeW g
end

/-- Syntactic positive (monotone-in-oracle) predicate for `OracleBoolProg`.
Oracle queries may appear only under monotone Boolean connectives (`bAnd`, `bOr`, `allListEnv`,
`bComp` with oracle-free argument, and `bIte` with oracle-free guard). -/
def IsPositiveB : OracleBoolProg → Bool
  | .bConst _ => true
  | .bNot p => IsOracleFreeB p
  | .bAnd p q => IsPositiveB p && IsPositiveB q
  | .bOr p q => IsPositiveB p && IsPositiveB q
  | .bIte c t f => IsOracleFreeB c && IsPositiveB t && IsPositiveB f
  | .headIsTrue e => IsOracleFreeW e
  | .isEmpty e => IsOracleFreeW e
  | .isTally e => IsOracleFreeW e
  | .eqWord e₁ e₂ => IsOracleFreeW e₁ && IsOracleFreeW e₂
  | .leLen e₁ e₂ => IsOracleFreeW e₁ && IsOracleFreeW e₂
  | .poolLookup ep ea eq => IsOracleFreeW ep && IsOracleFreeW ea && IsOracleFreeW eq
  | .allListEnv p env g => IsPositiveB p && IsOracleFreeW env && IsOracleFreeW g
  | .query e => IsOracleFreeW e
  | .bComp p g => IsPositiveB p && IsOracleFreeW g

/-- Oracle-free programs evaluate identically across all oracles and issue zero queries. -/
theorem eval_and_queries_of_oracleFree :
    (∀ (w : OracleWordProg), IsOracleFreeW w = true →
      ∀ (A B : Oracle) (x : Word), evalW A w x = evalW B w x ∧ queriesW A w x = []) ∧
    (∀ (p : OracleBoolProg), IsOracleFreeB p = true →
      ∀ (A B : Oracle) (x : Word), evalB A p x = evalB B p x ∧ queriesB A p x = []) := ⟨goW, goB⟩
where
  goW (w : OracleWordProg) (hw : IsOracleFreeW w = true) (A B : Oracle) (x : Word) :
      evalW A w x = evalW B w x ∧ queriesW A w x = [] := by
    cases w with
    | id | const _ => simp [evalW, queriesW]
    | fst e | snd e | cons _ e | tail e | evenBits e | normList e
      | polyPad _ _ e | tallyPoolEnc _ _ e =>
      obtain ⟨he, hq⟩ := goW e hw A B x
      simp [evalW, queriesW, he, hq]
    | pair e₁ e₂ | append e₁ e₂ | takeLen e₁ e₂ =>
      simp only [IsOracleFreeW, Bool.and_eq_true] at hw
      obtain ⟨h1, q1⟩ := goW e₁ hw.1 A B x
      obtain ⟨h2, q2⟩ := goW e₂ hw.2 A B x
      simp [evalW, queriesW, h1, h2, q1, q2]
    | zipCerts ep ea ec =>
      simp only [IsOracleFreeW, Bool.and_eq_true] at hw
      obtain ⟨h1, q1⟩ := goW ep hw.1.1 A B x
      obtain ⟨h2, q2⟩ := goW ea hw.1.2 A B x
      obtain ⟨h3, q3⟩ := goW ec hw.2 A B x
      simp [evalW, queriesW, h1, h2, h3, q1, q2, q3]
    | ite c t f =>
      simp only [IsOracleFreeW, Bool.and_eq_true] at hw
      obtain ⟨hc, qc⟩ := goB c hw.1.1 A B x
      obtain ⟨ht, qt⟩ := goW t hw.1.2 A B x
      obtain ⟨hf, qf⟩ := goW f hw.2 A B x
      simp only [evalW, queriesW, hc, qc, List.nil_append]
      split_ifs <;> simp [ht, hf, qt, qf]
    | comp f g =>
      simp only [IsOracleFreeW, Bool.and_eq_true] at hw
      obtain ⟨hg, qg⟩ := goW g hw.2 A B x
      obtain ⟨hf, qf⟩ := goW f hw.1 A B (evalW B g x)
      simp [evalW, queriesW, hg, qg, hf, qf]
    | iter cnt base cap step =>
      simp only [IsOracleFreeW, Bool.and_eq_true] at hw
      obtain ⟨hcnt, qcnt⟩ := goW cnt hw.1.1.1 A B x
      obtain ⟨hbase, qbase⟩ := goW base hw.1.1.2 A B x
      obtain ⟨hcap, qcap⟩ := goW cap hw.1.2 A B x
      have hstep : ∀ acc, evalW A step (pairWord x acc) = evalW B step (pairWord x acc) :=
        fun acc => (goW step hw.2 A B (pairWord x acc)).1
      have qstep : ∀ acc, queriesW A step (pairWord x acc) = [] :=
        fun acc => (goW step hw.2 A B (pairWord x acc)).2
      have hloop : ∀ n capLen acc,
          iterLoop n capLen (fun a => evalW A step (pairWord x a)) acc =
          iterLoop n capLen (fun a => evalW B step (pairWord x a)) acc := by
        intro n capLen
        induction n with
        | zero => intro _; rfl
        | succ n ih => intro acc; simp [iterLoop, hstep acc, ih]
      have hqloop : ∀ n capLen acc,
          iterLoopQueries n capLen (fun a => evalW A step (pairWord x a))
            (fun a => queriesW A step (pairWord x a)) acc = [] := by
        intro n capLen
        induction n with
        | zero => intro _; rfl
        | succ n ih => intro acc; simp [iterLoopQueries, qstep acc, ih]
      simp [evalW, queriesW, hcnt, hbase, hcap, qcnt, qbase, qcap, hloop, hqloop]
    | mapOracleList _ => simp [IsOracleFreeW] at hw
    | mapListEnv p env g =>
      simp only [IsOracleFreeW, Bool.and_eq_true] at hw
      obtain ⟨he, qe⟩ := goW env hw.1.2 A B x
      obtain ⟨hg, qg⟩ := goW g hw.2 A B x
      have hp : ∀ q, evalB A p (pairWord (evalW B env x) q) =
          evalB B p (pairWord (evalW B env x) q) :=
        fun q => (goB p hw.1.1 A B (pairWord (evalW B env x) q)).1
      have qp : ∀ q, queriesB A p (pairWord (evalW B env x) q) = [] :=
        fun q => (goB p hw.1.1 A B (pairWord (evalW B env x) q)).2
      simp [evalW, queriesW, he, qe, hg, qg, hp, qp]
  goB (p : OracleBoolProg) (hp : IsOracleFreeB p = true) (A B : Oracle) (x : Word) :
      evalB A p x = evalB B p x ∧ queriesB A p x = [] := by
    cases p with
    | bConst _ => simp [evalB, queriesB]
    | bNot p =>
      obtain ⟨he, hq⟩ := goB p hp A B x
      simp [evalB, queriesB, he, hq]
    | bAnd p q | bOr p q =>
      simp only [IsOracleFreeB, Bool.and_eq_true] at hp
      obtain ⟨h1, q1⟩ := goB p hp.1 A B x
      obtain ⟨h2, q2⟩ := goB q hp.2 A B x
      simp [evalB, queriesB, h1, h2, q1, q2]
    | bIte c t f =>
      simp only [IsOracleFreeB, Bool.and_eq_true] at hp
      obtain ⟨hc, qc⟩ := goB c hp.1.1 A B x
      obtain ⟨ht, qt⟩ := goB t hp.1.2 A B x
      obtain ⟨hf, qf⟩ := goB f hp.2 A B x
      simp only [evalB, queriesB, hc, qc, List.nil_append]
      split_ifs <;> simp [ht, hf, qt, qf]
    | headIsTrue e | isEmpty e | isTally e =>
      obtain ⟨he, hq⟩ := goW e hp A B x
      simp [evalB, queriesB, he, hq]
    | eqWord e₁ e₂ | leLen e₁ e₂ =>
      simp only [IsOracleFreeB, Bool.and_eq_true] at hp
      obtain ⟨h1, q1⟩ := goW e₁ hp.1 A B x
      obtain ⟨h2, q2⟩ := goW e₂ hp.2 A B x
      simp [evalB, queriesB, h1, h2, q1, q2]
    | poolLookup ep ea eq =>
      simp only [IsOracleFreeB, Bool.and_eq_true] at hp
      obtain ⟨h1, q1⟩ := goW ep hp.1.1 A B x
      obtain ⟨h2, q2⟩ := goW ea hp.1.2 A B x
      obtain ⟨h3, q3⟩ := goW eq hp.2 A B x
      simp [evalB, queriesB, h1, h2, h3, q1, q2, q3]
    | allListEnv p env g =>
      simp only [IsOracleFreeB, Bool.and_eq_true] at hp
      obtain ⟨he, qe⟩ := goW env hp.1.2 A B x
      obtain ⟨hg, qg⟩ := goW g hp.2 A B x
      have hp1 : ∀ q, evalB A p (pairWord (evalW B env x) q) =
          evalB B p (pairWord (evalW B env x) q) :=
        fun q => (goB p hp.1.1 A B (pairWord (evalW B env x) q)).1
      have qp1 : ∀ q, queriesB A p (pairWord (evalW B env x) q) = [] :=
        fun q => (goB p hp.1.1 A B (pairWord (evalW B env x) q)).2
      simp [evalB, queriesB, he, qe, hg, qg, hp1, qp1]
    | query _ => simp [IsOracleFreeB] at hp
    | bComp p g =>
      simp only [IsOracleFreeB, Bool.and_eq_true] at hp
      obtain ⟨hg, qg⟩ := goW g hp.2 A B x
      obtain ⟨h1, q1⟩ := goB p hp.1 A B (evalW B g x)
      simp [evalB, queriesB, hg, qg, h1, q1]

/-- Every oracle-free `OracleWordProg` evaluates identically across all oracles. -/
theorem evalW_of_oracleFree {w : OracleWordProg} (hw : IsOracleFreeW w = true)
    (A B : Oracle) (x : Word) : evalW A w x = evalW B w x :=
  (eval_and_queries_of_oracleFree.1 w hw A B x).1

/-- Every oracle-free `OracleWordProg` issues zero oracle queries. -/
theorem queriesW_of_oracleFree {w : OracleWordProg} (hw : IsOracleFreeW w = true)
    (A : Oracle) (x : Word) : queriesW A w x = [] :=
  (eval_and_queries_of_oracleFree.1 w hw A A x).2

/-- Every oracle-free `OracleBoolProg` evaluates identically across all oracles. -/
theorem evalB_of_oracleFree {p : OracleBoolProg} (hp : IsOracleFreeB p = true)
    (A B : Oracle) (x : Word) : evalB A p x = evalB B p x :=
  (eval_and_queries_of_oracleFree.2 p hp A B x).1

/-- Every oracle-free `OracleBoolProg` issues zero oracle queries. -/
theorem queriesB_of_oracleFree {p : OracleBoolProg} (hp : IsOracleFreeB p = true)
    (A : Oracle) (x : Word) : queriesB A p x = [] :=
  (eval_and_queries_of_oracleFree.2 p hp A A x).2

/-- Every oracle-free `OracleBoolProg` is syntactically positive. -/
theorem isPositiveB_of_oracleFree {p : OracleBoolProg} (hp : IsOracleFreeB p = true) :
    IsPositiveB p = true := by
  cases p with
  | bConst _ => rfl
  | bNot p => exact hp
  | bAnd p q =>
    simp only [IsOracleFreeB, Bool.and_eq_true] at hp
    simp [IsPositiveB, isPositiveB_of_oracleFree hp.1, isPositiveB_of_oracleFree hp.2]
  | bOr p q =>
    simp only [IsOracleFreeB, Bool.and_eq_true] at hp
    simp [IsPositiveB, isPositiveB_of_oracleFree hp.1, isPositiveB_of_oracleFree hp.2]
  | bIte c t f =>
    simp only [IsOracleFreeB, Bool.and_eq_true] at hp
    simp [IsPositiveB, hp.1.1, isPositiveB_of_oracleFree hp.1.2, isPositiveB_of_oracleFree hp.2]
  | headIsTrue _ | isEmpty _ | isTally _ | eqWord _ _ | leLen _ _ | poolLookup _ _ _ => exact hp
  | allListEnv p env g =>
    simp only [IsOracleFreeB, Bool.and_eq_true] at hp
    simp [IsPositiveB, isPositiveB_of_oracleFree hp.1.1, hp.1.2, hp.2]
  | query _ => simp [IsOracleFreeB] at hp
  | bComp p g =>
    simp only [IsOracleFreeB, Bool.and_eq_true] at hp
    simp [IsPositiveB, isPositiveB_of_oracleFree hp.1, hp.2]

/-- Soundness of syntactic positivity: every `IsPositiveB` program is monotone in its oracle. -/
theorem evalB_mono_of_isPositiveB {p : OracleBoolProg} (hp : IsPositiveB p = true)
    {A B : Oracle} (hsub : oracleSub A B) (x : Word) :
    evalB A p x = true → evalB B p x = true := by
  cases p with
  | bConst b => exact id
  | bNot q =>
    simp only [IsPositiveB] at hp
    simp only [evalB, evalB_of_oracleFree hp A B x]
    exact id
  | bAnd q r =>
    simp only [IsPositiveB, Bool.and_eq_true] at hp
    simp only [evalB, Bool.and_eq_true]
    rintro ⟨hq, hr⟩
    exact ⟨evalB_mono_of_isPositiveB hp.1 hsub x hq, evalB_mono_of_isPositiveB hp.2 hsub x hr⟩
  | bOr q r =>
    simp only [IsPositiveB, Bool.and_eq_true] at hp
    simp only [evalB, Bool.or_eq_true]
    rintro (hq | hr)
    · exact Or.inl (evalB_mono_of_isPositiveB hp.1 hsub x hq)
    · exact Or.inr (evalB_mono_of_isPositiveB hp.2 hsub x hr)
  | bIte c t f =>
    simp only [IsPositiveB, Bool.and_eq_true] at hp
    simp only [evalB]
    rw [evalB_of_oracleFree hp.1.1 A B x]
    split_ifs
    · exact evalB_mono_of_isPositiveB hp.1.2 hsub x
    · exact evalB_mono_of_isPositiveB hp.2 hsub x
  | headIsTrue e | isEmpty e | isTally e =>
    simp only [IsPositiveB] at hp
    simp only [evalB, evalW_of_oracleFree hp A B x]
    exact id
  | eqWord e₁ e₂ | leLen e₁ e₂ =>
    simp only [IsPositiveB, Bool.and_eq_true] at hp
    simp only [evalB, evalW_of_oracleFree hp.1 A B x, evalW_of_oracleFree hp.2 A B x]
    exact id
  | poolLookup ep ea eq =>
    simp only [IsPositiveB, Bool.and_eq_true] at hp
    simp only [evalB, evalW_of_oracleFree hp.1.1 A B x, evalW_of_oracleFree hp.1.2 A B x,
      evalW_of_oracleFree hp.2 A B x]
    exact id
  | allListEnv q env g =>
    simp only [IsPositiveB, Bool.and_eq_true] at hp
    simp only [evalB, evalW_of_oracleFree hp.1.2 A B x, evalW_of_oracleFree hp.2 A B x,
      List.all_eq_true]
    intro hall u hu
    exact evalB_mono_of_isPositiveB hp.1.1 hsub (pairWord (evalW B env x) u) (hall u hu)
  | query e =>
    simp only [IsPositiveB] at hp
    simp only [evalB, evalW_of_oracleFree hp A B x]
    exact hsub _
  | bComp q g =>
    simp only [IsPositiveB, Bool.and_eq_true] at hp
    simp only [evalB, evalW_of_oracleFree hp.2 A B x]
    exact evalB_mono_of_isPositiveB hp.1 hsub (evalW B g x)

/-- Oracle-agreement invariance for `OracleWordProg` and `OracleBoolProg`. -/
theorem eval_and_queries_congr_mut :
    (∀ (w : OracleWordProg) (A B : Oracle) (x : Word),
      (∀ q ∈ queriesW A w x, B q = A q) →
        evalW B w x = evalW A w x ∧ queriesW B w x = queriesW A w x) ∧
    (∀ (p : OracleBoolProg) (A B : Oracle) (x : Word),
      (∀ q ∈ queriesB A p x, B q = A q) →
        evalB B p x = evalB A p x ∧ queriesB B p x = queriesB A p x) := ⟨goW, goB⟩
where
  goW (w : OracleWordProg) (A B : Oracle) (x : Word)
      (h : ∀ q ∈ queriesW A w x, B q = A q) :
      evalW B w x = evalW A w x ∧ queriesW B w x = queriesW A w x := by
    cases w with
    | id | const _ => simp [evalW, queriesW]
    | fst e | snd e | cons _ e | tail e | evenBits e | normList e
      | polyPad _ _ e | tallyPoolEnc _ _ e =>
      obtain ⟨he, hq⟩ := goW e A B x h
      simp [evalW, queriesW, he, hq]
    | pair e₁ e₂ | append e₁ e₂ | takeLen e₁ e₂ =>
      obtain ⟨h1, q1⟩ := goW e₁ A B x (fun q hq => h q (by simp [queriesW, hq]))
      obtain ⟨h2, q2⟩ := goW e₂ A B x (fun q hq => h q (by simp [queriesW, hq]))
      simp [evalW, queriesW, h1, h2, q1, q2]
    | zipCerts ep ea ec =>
      obtain ⟨h1, q1⟩ := goW ep A B x (fun q hq => h q (by simp [queriesW, hq]))
      obtain ⟨h2, q2⟩ := goW ea A B x (fun q hq => h q (by simp [queriesW, hq]))
      obtain ⟨h3, q3⟩ := goW ec A B x (fun q hq => h q (by simp [queriesW, hq]))
      simp [evalW, queriesW, h1, h2, h3, q1, q2, q3]
    | ite c t f =>
      obtain ⟨hc, qc⟩ := goB c A B x (fun q hq => h q (by simp [queriesW, hq]))
      cases hval : evalB A c x
      · obtain ⟨hf, qf⟩ := goW f A B x (fun q hq => h q (by simp [queriesW, hval, hq]))
        simp [evalW, queriesW, hc, hval, qc, hf, qf]
      · obtain ⟨ht, qt⟩ := goW t A B x (fun q hq => h q (by simp [queriesW, hval, hq]))
        simp [evalW, queriesW, hc, hval, qc, ht, qt]
    | comp f g =>
      obtain ⟨hg, qg⟩ := goW g A B x (fun q hq => h q (by simp [queriesW, hq]))
      obtain ⟨hf, qf⟩ := goW f A B (evalW A g x) (fun q hq => h q (by simp [queriesW, hq]))
      simp [evalW, queriesW, hg, qg, hf, qf]
    | iter cnt base cap step =>
      obtain ⟨hcnt, qcnt⟩ := goW cnt A B x (fun q hq => h q (by simp [queriesW, hq]))
      obtain ⟨hbase, qbase⟩ := goW base A B x (fun q hq => h q (by simp [queriesW, hq]))
      obtain ⟨hcap, qcap⟩ := goW cap A B x (fun q hq => h q (by simp [queriesW, hq]))
      have hrem : ∀ q ∈ iterLoopQueries (evalW A cnt x).length (evalW A cap x).length
          (fun acc => evalW A step (pairWord x acc))
          (fun acc => queriesW A step (pairWord x acc))
          (evalW A base x), B q = A q :=
        fun q hq => h q (by simp [queriesW, hq])
      have hloop : ∀ n capLen acc,
          (∀ q ∈ iterLoopQueries n capLen (fun a => evalW A step (pairWord x a))
            (fun a => queriesW A step (pairWord x a)) acc, B q = A q) →
          iterLoop n capLen (fun a => evalW B step (pairWord x a)) acc =
            iterLoop n capLen (fun a => evalW A step (pairWord x a)) acc ∧
          iterLoopQueries n capLen (fun a => evalW B step (pairWord x a))
            (fun a => queriesW B step (pairWord x a)) acc =
            iterLoopQueries n capLen (fun a => evalW A step (pairWord x a))
              (fun a => queriesW A step (pairWord x a)) acc := by
        intro n capLen
        induction n with
        | zero => intro acc _; simp [iterLoop, iterLoopQueries]
        | succ n ih =>
          intro acc hacc
          obtain ⟨hs, qs⟩ := goW step A B (pairWord x acc)
            (fun q hq => hacc q (by simp [iterLoopQueries, hq]))
          obtain ⟨hl, ql⟩ := ih ((evalW A step (pairWord x acc)).take capLen)
            (fun q hq => hacc q (by simp [iterLoopQueries, hq]))
          simp [iterLoop, iterLoopQueries, hs, qs, hl, ql]
      obtain ⟨hl, ql⟩ := hloop _ _ _ hrem
      simp [evalW, queriesW, hcnt, hbase, hcap, qcnt, qbase, qcap, hl, ql]
    | mapOracleList g =>
      obtain ⟨hg, qg⟩ := goW g A B x (fun q hq => h q (by simp [queriesW, hq]))
      have hmap : (wordListDecode (evalW A g x)).map B = (wordListDecode (evalW A g x)).map A :=
        List.map_congr_left (fun q hq => h q (by simp [queriesW, hq]))
      simp [evalW, queriesW, hg, qg, hmap]
    | mapListEnv p env g =>
      obtain ⟨he, qe⟩ := goW env A B x (fun q hq => h q (by simp [queriesW, hq]))
      obtain ⟨hg, qg⟩ := goW g A B x (fun q hq => h q (by simp [queriesW, hq]))
      have hqlist : ∀ q ∈ wordListDecode (evalW A g x),
          evalB B p (pairWord (evalW A env x) q) = evalB A p (pairWord (evalW A env x) q) ∧
          queriesB B p (pairWord (evalW A env x) q) = queriesB A p (pairWord (evalW A env x) q) :=
        fun q hq => goB p A B (pairWord (evalW A env x) q) (fun r hr => h r (by
          simp only [queriesW, List.mem_append, List.mem_flatMap]
          exact Or.inr ⟨q, hq, hr⟩))
      have hmap : (wordListDecode (evalW A g x)).map (fun q => evalB B p (pairWord (evalW A env x) q)) =
          (wordListDecode (evalW A g x)).map (fun q => evalB A p (pairWord (evalW A env x) q)) :=
        List.map_congr_left (fun q hq => (hqlist q hq).1)
      have hflat : ∀ qs : List Word,
          (∀ q ∈ qs, queriesB B p (pairWord (evalW A env x) q) =
            queriesB A p (pairWord (evalW A env x) q)) →
          qs.flatMap (fun q => queriesB B p (pairWord (evalW A env x) q)) =
            qs.flatMap (fun q => queriesB A p (pairWord (evalW A env x) q)) := by
        intro qs hqs
        induction qs with
        | nil => rfl
        | cons q rest ih =>
          simp [hqs q (List.Mem.head _), ih (fun r hr => hqs r (List.Mem.tail _ hr))]
      simp [evalW, queriesW, he, qe, hg, qg, hmap, hflat _ (fun q hq => (hqlist q hq).2)]
  goB (p : OracleBoolProg) (A B : Oracle) (x : Word)
      (h : ∀ q ∈ queriesB A p x, B q = A q) :
      evalB B p x = evalB A p x ∧ queriesB B p x = queriesB A p x := by
    cases p with
    | bConst _ => simp [evalB, queriesB]
    | bNot p =>
      obtain ⟨he, hq⟩ := goB p A B x h
      simp [evalB, queriesB, he, hq]
    | bAnd p q | bOr p q =>
      obtain ⟨h1, q1⟩ := goB p A B x (fun r hr => h r (by simp [queriesB, hr]))
      obtain ⟨h2, q2⟩ := goB q A B x (fun r hr => h r (by simp [queriesB, hr]))
      simp [evalB, queriesB, h1, h2, q1, q2]
    | bIte c t f =>
      obtain ⟨hc, qc⟩ := goB c A B x (fun r hr => h r (by simp [queriesB, hr]))
      cases hval : evalB A c x
      · obtain ⟨hf, qf⟩ := goB f A B x (fun r hr => h r (by simp [queriesB, hval, hr]))
        simp [evalB, queriesB, hc, hval, qc, hf, qf]
      · obtain ⟨ht, qt⟩ := goB t A B x (fun r hr => h r (by simp [queriesB, hval, hr]))
        simp [evalB, queriesB, hc, hval, qc, ht, qt]
    | headIsTrue e | isEmpty e | isTally e =>
      obtain ⟨he, hq⟩ := goW e A B x h
      simp [evalB, queriesB, he, hq]
    | eqWord e₁ e₂ | leLen e₁ e₂ =>
      obtain ⟨h1, q1⟩ := goW e₁ A B x (fun r hr => h r (by simp [queriesB, hr]))
      obtain ⟨h2, q2⟩ := goW e₂ A B x (fun r hr => h r (by simp [queriesB, hr]))
      simp [evalB, queriesB, h1, h2, q1, q2]
    | poolLookup ep ea eq =>
      obtain ⟨h1, q1⟩ := goW ep A B x (fun r hr => h r (by simp [queriesB, hr]))
      obtain ⟨h2, q2⟩ := goW ea A B x (fun r hr => h r (by simp [queriesB, hr]))
      obtain ⟨h3, q3⟩ := goW eq A B x (fun r hr => h r (by simp [queriesB, hr]))
      simp [evalB, queriesB, h1, h2, h3, q1, q2, q3]
    | allListEnv p env g =>
      obtain ⟨he, qe⟩ := goW env A B x (fun r hr => h r (by simp [queriesB, hr]))
      obtain ⟨hg, qg⟩ := goW g A B x (fun r hr => h r (by simp [queriesB, hr]))
      have hqlist : ∀ q ∈ wordListDecode (evalW A g x),
          evalB B p (pairWord (evalW A env x) q) = evalB A p (pairWord (evalW A env x) q) ∧
          queriesB B p (pairWord (evalW A env x) q) = queriesB A p (pairWord (evalW A env x) q) :=
        fun q hq => goB p A B (pairWord (evalW A env x) q) (fun r hr => h r (by
          simp only [queriesB, List.mem_append, List.mem_flatMap]
          exact Or.inr ⟨q, hq, hr⟩))
      have hall : ∀ qs : List Word,
          (∀ q ∈ qs, evalB B p (pairWord (evalW A env x) q) =
            evalB A p (pairWord (evalW A env x) q)) →
          qs.all (fun q => evalB B p (pairWord (evalW A env x) q)) =
            qs.all (fun q => evalB A p (pairWord (evalW A env x) q)) := by
        intro qs hqs
        induction qs with
        | nil => rfl
        | cons q rest ih =>
          simp [hqs q (List.Mem.head _), ih (fun r hr => hqs r (List.Mem.tail _ hr))]
      have hflat : ∀ qs : List Word,
          (∀ q ∈ qs, queriesB B p (pairWord (evalW A env x) q) =
            queriesB A p (pairWord (evalW A env x) q)) →
          qs.flatMap (fun q => queriesB B p (pairWord (evalW A env x) q)) =
            qs.flatMap (fun q => queriesB A p (pairWord (evalW A env x) q)) := by
        intro qs hqs
        induction qs with
        | nil => rfl
        | cons q rest ih =>
          simp [hqs q (List.Mem.head _), ih (fun r hr => hqs r (List.Mem.tail _ hr))]
      simp [evalB, queriesB, he, qe, hg, qg,
        hall _ (fun q hq => (hqlist q hq).1), hflat _ (fun q hq => (hqlist q hq).2)]
    | query e =>
      obtain ⟨he, hq⟩ := goW e A B x (fun r hr => h r (by simp [queriesB, hr]))
      have htop : B (evalW A e x) = A (evalW A e x) := h (evalW A e x) (by simp [queriesB])
      simp [evalB, queriesB, he, hq, htop]
    | bComp p g =>
      obtain ⟨hg, qg⟩ := goW g A B x (fun r hr => h r (by simp [queriesB, hr]))
      obtain ⟨hp, qp⟩ := goB p A B (evalW A g x) (fun r hr => h r (by simp [queriesB, hr]))
      simp [evalB, queriesB, hg, qg, hp, qp]

/-- Oracle-agreement invariance for `OracleWordProg`. -/
theorem evalW_congr_queries {w : OracleWordProg} {A B : Oracle} {x : Word}
    (h : ∀ q ∈ queriesW A w x, B q = A q) :
    evalW B w x = evalW A w x ∧ queriesW B w x = queriesW A w x :=
  eval_and_queries_congr_mut.1 w A B x h

/-- Oracle-agreement invariance for `OracleBoolProg`. -/
theorem evalB_congr_queries {p : OracleBoolProg} {A B : Oracle} {x : Word}
    (h : ∀ q ∈ queriesB A p x, B q = A q) :
    evalB B p x = evalB A p x ∧ queriesB B p x = queriesB A p x :=
  eval_and_queries_congr_mut.2 p A B x h

/-! ## Section 5: Computable Polynomial Bounds, Pool Substitution, Inlining, and Gödel Coding -/

/-- Monotone polynomial envelope `coeff * (n + 1) ^ deg`. -/
structure PolyEnv where
  coeff : Nat
  deg : Nat
  deriving DecidableEq

namespace PolyEnv

/-- Evaluates the polynomial envelope at input length `n`. -/
def eval (p : PolyEnv) (n : Nat) : Nat := p.coeff * (n + 1) ^ p.deg

/-- Constant polynomial envelope `c`. -/
def const (c : Nat) : PolyEnv := ⟨c, 0⟩

/-- Linear polynomial envelope `c * (n + 1)`. -/
def linear (c : Nat) : PolyEnv := ⟨c, 1⟩

/-- Pointwise dominating sum of two polynomial envelopes. -/
def add (p q : PolyEnv) : PolyEnv := ⟨p.coeff + q.coeff, max p.deg q.deg⟩

/-- Pointwise dominating product of two polynomial envelopes. -/
def mul (p q : PolyEnv) : PolyEnv := ⟨p.coeff * q.coeff, p.deg + q.deg⟩

/-- Pointwise dominating composition `p(q(n))`. -/
def comp (p q : PolyEnv) : PolyEnv :=
  ⟨p.coeff * (q.coeff + 1) ^ p.deg, p.deg * q.deg⟩

/-- Monotonicity of `PolyEnv.eval`. -/
theorem eval_mono (p : PolyEnv) {m n : Nat} (h : m ≤ n) : p.eval m ≤ p.eval n := by
  unfold eval
  exact Nat.mul_le_mul_left p.coeff (Nat.pow_le_pow_left (by omega) p.deg)

/-- Constant evaluation identity for `PolyEnv.const`. -/
@[simp] theorem eval_const (c n : Nat) : (PolyEnv.const c).eval n = c := by
  simp [eval, const]

/-- Linear evaluation identity for `PolyEnv.linear`. -/
@[simp] theorem eval_linear (c n : Nat) : (PolyEnv.linear c).eval n = c * (n + 1) := by
  simp [eval, linear]

/-- Upper bound property of `PolyEnv.add`. -/
theorem eval_le_add (p q : PolyEnv) (n : Nat) :
    p.eval n + q.eval n ≤ (p.add q).eval n := by
  unfold eval add
  dsimp only
  have h1 : (n + 1) ^ p.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
  have h2 : (n + 1) ^ q.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
  have hm1 := Nat.mul_le_mul_left p.coeff h1
  have hm2 := Nat.mul_le_mul_left q.coeff h2
  rw [Nat.add_mul]
  omega

/-- Left projection bound into `PolyEnv.add`. -/
theorem eval_le_add_left (p q : PolyEnv) (n : Nat) : p.eval n ≤ (p.add q).eval n :=
  Nat.le_trans (Nat.le_add_right _ _) (eval_le_add p q n)

/-- Right projection bound into `PolyEnv.add`. -/
theorem eval_le_add_right (p q : PolyEnv) (n : Nat) : q.eval n ≤ (p.add q).eval n :=
  Nat.le_trans (Nat.le_add_left _ _) (eval_le_add p q n)

/-- Monotone addition bound into `PolyEnv.add`. -/
theorem eval_add_le {a b n : Nat} {p q : PolyEnv}
    (ha : a ≤ p.eval n) (hb : b ≤ q.eval n) : a + b ≤ (p.add q).eval n :=
  Nat.le_trans (Nat.add_le_add ha hb) (eval_le_add p q n)

/-- Monotone additive-one bound into `p.add (const 1)`. -/
theorem eval_add_const_le {a n : Nat} {p : PolyEnv}
    (ha : a ≤ p.eval n) : a + 1 ≤ (p.add (PolyEnv.const 1)).eval n :=
  eval_add_le ha (by simp)

/-- Exact identity for `PolyEnv.mul`. -/
theorem eval_mul (p q : PolyEnv) (n : Nat) :
    p.eval n * q.eval n = (p.mul q).eval n := by
  unfold eval mul
  dsimp only
  rw [Nat.pow_add]
  ring

/-- Monotone product bound into `PolyEnv.mul`. -/
theorem eval_mul_le {a b n : Nat} {p q : PolyEnv}
    (ha : a ≤ p.eval n) (hb : b ≤ q.eval n) : a * b ≤ (p.mul q).eval n := by
  rw [← eval_mul]
  exact Nat.mul_le_mul ha hb

/-- Monotone constant-scaling bound into `(const c).mul p`. -/
theorem eval_const_mul_le {a n : Nat} {p : PolyEnv} (c : Nat := 2)
    (ha : a ≤ p.eval n) : c * a ≤ ((PolyEnv.const c).mul p).eval n :=
  eval_mul_le (by simp) ha

/-- Upper bound property of `PolyEnv.comp`. -/
theorem eval_comp_le (p q : PolyEnv) (n : Nat) :
    p.eval (q.eval n) ≤ (p.comp q).eval n := by
  unfold eval comp
  dsimp only
  have hbase : q.coeff * (n + 1) ^ q.deg + 1 ≤ (q.coeff + 1) * (n + 1) ^ q.deg := by
    have hpow : 1 ≤ (n + 1) ^ q.deg := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hpow := Nat.pow_le_pow_left hbase p.deg
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm q.deg p.deg] at hpow
  calc
    p.coeff * (q.coeff * (n + 1) ^ q.deg + 1) ^ p.deg
        ≤ p.coeff * ((q.coeff + 1) ^ p.deg * (n + 1) ^ (p.deg * q.deg)) :=
          Nat.mul_le_mul_left p.coeff hpow
    _ = p.coeff * (q.coeff + 1) ^ p.deg * (n + 1) ^ (p.deg * q.deg) := by ring

/-- Monotone composition bound into `PolyEnv.comp`. -/
theorem eval_comp_mono_le {m n : Nat} {p q : PolyEnv}
    (hm : m ≤ q.eval n) : p.eval m ≤ (p.comp q).eval n :=
  Nat.le_trans (eval_mono p hm) (eval_comp_le p q n)

end PolyEnv

/-- Unified syntactic polynomial resource bound record for an `OracleWordProg` or
`OracleBoolProg`, simultaneously bounding output length, step count, query count, and max
query length. -/
structure ProgBounds where
  outEnv : PolyEnv
  stepEnv : PolyEnv
  qCountEnv : PolyEnv
  qLenEnv : PolyEnv
  deriving DecidableEq

mutual
  /-- Computable syntactic polynomial resource bounds for `OracleWordProg`. -/
  def progBoundsW : OracleWordProg → ProgBounds
    | .id => ⟨PolyEnv.linear 1, PolyEnv.linear 1, PolyEnv.const 0, PolyEnv.const 0⟩
    | .const c => ⟨PolyEnv.const c.length, PolyEnv.const (c.length + 1),
        PolyEnv.const 0, PolyEnv.const 0⟩
    | .fst e | .snd e | .evenBits e | .normList e =>
      let be := progBoundsW e
      ⟨be.outEnv, be.stepEnv.add (be.outEnv.add (PolyEnv.const 1)), be.qCountEnv, be.qLenEnv⟩
    | .pair e₁ e₂ =>
      let b₁ := progBoundsW e₁
      let b₂ := progBoundsW e₂
      let outE := ((PolyEnv.const 2).mul b₁.outEnv).add (b₂.outEnv.add (PolyEnv.const 1))
      let stepE := (b₁.stepEnv.add b₂.stepEnv).add (outE.add (PolyEnv.const 1))
      ⟨outE, stepE, b₁.qCountEnv.add b₂.qCountEnv, b₁.qLenEnv.add b₂.qLenEnv⟩
    | .cons _ e =>
      let be := progBoundsW e
      ⟨be.outEnv.add (PolyEnv.const 1), be.stepEnv.add (PolyEnv.const 1),
        be.qCountEnv, be.qLenEnv⟩
    | .tail e =>
      let be := progBoundsW e
      ⟨be.outEnv, be.stepEnv.add (PolyEnv.const 1), be.qCountEnv, be.qLenEnv⟩
    | .append e₁ e₂ =>
      let b₁ := progBoundsW e₁
      let b₂ := progBoundsW e₂
      let outE := b₁.outEnv.add b₂.outEnv
      let stepE := (b₁.stepEnv.add b₂.stepEnv).add (outE.add (PolyEnv.const 1))
      ⟨outE, stepE, b₁.qCountEnv.add b₂.qCountEnv, b₁.qLenEnv.add b₂.qLenEnv⟩
    | .takeLen e₁ e₂ =>
      let b₁ := progBoundsW e₁
      let b₂ := progBoundsW e₂
      let stepE := (b₁.stepEnv.add b₂.stepEnv).add (b₂.outEnv.add (PolyEnv.const 1))
      ⟨b₁.outEnv, stepE, b₁.qCountEnv.add b₂.qCountEnv, b₁.qLenEnv.add b₂.qLenEnv⟩
    | .polyPad c k e =>
      let be := progBoundsW e
      let padE := PolyEnv.comp ⟨c, k⟩ be.outEnv
      ⟨padE, be.stepEnv.add (padE.add (PolyEnv.const 1)), be.qCountEnv, be.qLenEnv⟩
    | .tallyPoolEnc c k e =>
      let be := progBoundsW e
      let mE := PolyEnv.comp ⟨c, k⟩ be.outEnv
      let outE := (mE.add (PolyEnv.const 1)).mul (((PolyEnv.const 2).mul mE).add (PolyEnv.const 1))
      ⟨outE, be.stepEnv.add (outE.add (PolyEnv.const 1)), be.qCountEnv, be.qLenEnv⟩
    | .zipCerts ep ea ec =>
      let bp := progBoundsW ep
      let ba := progBoundsW ea
      let bc := progBoundsW ec
      let outE := ((PolyEnv.const 2).mul bp.outEnv).add
        (((PolyEnv.const 14).mul ba.outEnv).add
          (((PolyEnv.const 2).mul bc.outEnv).add (PolyEnv.const 1)))
      let stepE := (bp.stepEnv.add (ba.stepEnv.add bc.stepEnv)).add (outE.add (PolyEnv.const 1))
      ⟨outE, stepE, bp.qCountEnv.add (ba.qCountEnv.add bc.qCountEnv),
        bp.qLenEnv.add (ba.qLenEnv.add bc.qLenEnv)⟩
    | .ite c t f =>
      let bc := progBoundsB c
      let bt := progBoundsW t
      let bf := progBoundsW f
      ⟨bt.outEnv.add bf.outEnv,
        bc.stepEnv.add ((bt.stepEnv.add bf.stepEnv).add (PolyEnv.const 1)),
        bc.qCountEnv.add (bt.qCountEnv.add bf.qCountEnv),
        bc.qLenEnv.add (bt.qLenEnv.add bf.qLenEnv)⟩
    | .comp f g =>
      let bf := progBoundsW f
      let bg := progBoundsW g
      ⟨bf.outEnv.comp bg.outEnv,
        bg.stepEnv.add ((bf.stepEnv.comp bg.outEnv).add (PolyEnv.const 1)),
        bg.qCountEnv.add (bf.qCountEnv.comp bg.outEnv),
        bg.qLenEnv.add (bf.qLenEnv.comp bg.outEnv)⟩
    | .iter cnt base cap step =>
      let bcnt := progBoundsW cnt
      let bbase := progBoundsW base
      let bcap := progBoundsW cap
      let bstep := progBoundsW step
      let outE := bbase.outEnv.add bcap.outEnv
      let argE := (PolyEnv.linear 2).add outE
      let perStepE := (bstep.stepEnv.comp argE).add (bcap.outEnv.add (PolyEnv.const 1))
      let loopStepE := (bcnt.outEnv.mul perStepE).add (PolyEnv.const 1)
      let stepE := (bcnt.stepEnv.add (bbase.stepEnv.add bcap.stepEnv)).add loopStepE
      let qCE := (bcnt.qCountEnv.add (bbase.qCountEnv.add bcap.qCountEnv)).add
        (bcnt.outEnv.mul (bstep.qCountEnv.comp argE))
      let qLE := (bcnt.qLenEnv.add (bbase.qLenEnv.add bcap.qLenEnv)).add
        (bstep.qLenEnv.comp argE)
      ⟨outE, stepE, qCE, qLE⟩
    | .mapOracleList g =>
      let bg := progBoundsW g
      ⟨bg.outEnv, bg.stepEnv.add (bg.outEnv.add (PolyEnv.const 1)),
        bg.qCountEnv.add bg.outEnv, bg.qLenEnv.add bg.outEnv⟩
    | .mapListEnv p env g =>
      let bp := progBoundsB p
      let benv := progBoundsW env
      let bg := progBoundsW g
      let argE := ((PolyEnv.const 2).mul benv.outEnv).add (bg.outEnv.add (PolyEnv.const 1))
      let pStepAt := (bp.stepEnv.comp argE).add (PolyEnv.const 1)
      let stepE := (benv.stepEnv.add bg.stepEnv).add ((bg.outEnv.mul pStepAt).add (PolyEnv.const 1))
      let qCE := (benv.qCountEnv.add bg.qCountEnv).add (bg.outEnv.mul (bp.qCountEnv.comp argE))
      let qLE := (benv.qLenEnv.add bg.qLenEnv).add (bp.qLenEnv.comp argE)
      ⟨bg.outEnv, stepE, qCE, qLE⟩

  /-- Computable syntactic polynomial resource bounds for `OracleBoolProg`. -/
  def progBoundsB : OracleBoolProg → ProgBounds
    | .bConst _ => ⟨PolyEnv.const 1, PolyEnv.const 1, PolyEnv.const 0, PolyEnv.const 0⟩
    | .bNot q =>
      let bq := progBoundsB q
      ⟨PolyEnv.const 1, bq.stepEnv.add (PolyEnv.const 1), bq.qCountEnv, bq.qLenEnv⟩
    | .bAnd q r | .bOr q r =>
      let bq := progBoundsB q
      let br := progBoundsB r
      ⟨PolyEnv.const 1, (bq.stepEnv.add br.stepEnv).add (PolyEnv.const 1),
        bq.qCountEnv.add br.qCountEnv, bq.qLenEnv.add br.qLenEnv⟩
    | .bIte c t f =>
      let bc := progBoundsB c
      let bt := progBoundsB t
      let bf := progBoundsB f
      ⟨PolyEnv.const 1,
        bc.stepEnv.add ((bt.stepEnv.add bf.stepEnv).add (PolyEnv.const 1)),
        bc.qCountEnv.add (bt.qCountEnv.add bf.qCountEnv),
        bc.qLenEnv.add (bt.qLenEnv.add bf.qLenEnv)⟩
    | .headIsTrue e | .isEmpty e =>
      let be := progBoundsW e
      ⟨PolyEnv.const 1, be.stepEnv.add (PolyEnv.const 1), be.qCountEnv, be.qLenEnv⟩
    | .isTally e =>
      let be := progBoundsW e
      ⟨PolyEnv.const 1, be.stepEnv.add (be.outEnv.add (PolyEnv.const 1)),
        be.qCountEnv, be.qLenEnv⟩
    | .eqWord e₁ e₂ | .leLen e₁ e₂ =>
      let b₁ := progBoundsW e₁
      let b₂ := progBoundsW e₂
      let stepE := (b₁.stepEnv.add b₂.stepEnv).add ((b₁.outEnv.add b₂.outEnv).add (PolyEnv.const 1))
      ⟨PolyEnv.const 1, stepE, b₁.qCountEnv.add b₂.qCountEnv, b₁.qLenEnv.add b₂.qLenEnv⟩
    | .poolLookup ep ea eq =>
      let bp := progBoundsW ep
      let ba := progBoundsW ea
      let bq := progBoundsW eq
      let stepE := (bp.stepEnv.add (ba.stepEnv.add bq.stepEnv)).add
        ((bp.outEnv.add bq.outEnv).add (PolyEnv.const 1))
      ⟨PolyEnv.const 1, stepE,
        bp.qCountEnv.add (ba.qCountEnv.add bq.qCountEnv),
        bp.qLenEnv.add (ba.qLenEnv.add bq.qLenEnv)⟩
    | .allListEnv p env g =>
      let bp := progBoundsB p
      let benv := progBoundsW env
      let bg := progBoundsW g
      let argE := ((PolyEnv.const 2).mul benv.outEnv).add (bg.outEnv.add (PolyEnv.const 1))
      let pStepAt := (bp.stepEnv.comp argE).add (PolyEnv.const 1)
      let stepE := (benv.stepEnv.add bg.stepEnv).add ((bg.outEnv.mul pStepAt).add (PolyEnv.const 1))
      let qCE := (benv.qCountEnv.add bg.qCountEnv).add (bg.outEnv.mul (bp.qCountEnv.comp argE))
      let qLE := (benv.qLenEnv.add bg.qLenEnv).add (bp.qLenEnv.comp argE)
      ⟨PolyEnv.const 1, stepE, qCE, qLE⟩
    | .query e =>
      let be := progBoundsW e
      ⟨PolyEnv.const 1, be.stepEnv.add (be.outEnv.add (PolyEnv.const 1)),
        be.qCountEnv.add (PolyEnv.const 1), be.qLenEnv.add be.outEnv⟩
    | .bComp q g =>
      let bq := progBoundsB q
      let bg := progBoundsW g
      ⟨PolyEnv.const 1,
        bg.stepEnv.add ((bq.stepEnv.comp bg.outEnv).add (PolyEnv.const 1)),
        bg.qCountEnv.add (bq.qCountEnv.comp bg.outEnv),
        bg.qLenEnv.add (bq.qLenEnv.comp bg.outEnv)⟩
end

private theorem list_sum_map_le {α : Type} (xs : List α) (f : α → Nat) (B : Nat)
    (h : ∀ a ∈ xs, f a ≤ B) : (xs.map f).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha := h a (List.Mem.head _)
    have hr := ih (fun b hb => h b (List.Mem.tail _ hb))
    nlinarith

private theorem list_flatMap_length_le {α β : Type} (xs : List α) (f : α → List β) (B : Nat)
    (h : ∀ a ∈ xs, (f a).length ≤ B) : (xs.flatMap f).length ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have ha := h a (List.Mem.head _)
    have hr := ih (fun b hb => h b (List.Mem.tail _ hb))
    nlinarith

/-- Soundness of the computable syntactic polynomial envelopes `progBoundsW` and `progBoundsB`
across all oracles `A` and inputs `x`. -/
theorem oracleProg_poly_bounds_sound :
    (∀ (w : OracleWordProg) (A : Oracle) (x : Word),
      (evalW A w x).length ≤ (progBoundsW w).outEnv.eval x.length ∧
      stepsW A w x ≤ (progBoundsW w).stepEnv.eval x.length ∧
      (queriesW A w x).length ≤ (progBoundsW w).qCountEnv.eval x.length ∧
      ∀ q ∈ queriesW A w x, q.length ≤ (progBoundsW w).qLenEnv.eval x.length) ∧
    (∀ (p : OracleBoolProg) (A : Oracle) (x : Word),
      stepsB A p x ≤ (progBoundsB p).stepEnv.eval x.length ∧
      (queriesB A p x).length ≤ (progBoundsB p).qCountEnv.eval x.length ∧
      ∀ q ∈ queriesB A p x, q.length ≤ (progBoundsB p).qLenEnv.eval x.length) := ⟨goW, goB⟩
where
  goW (w : OracleWordProg) (A : Oracle) (x : Word) :
      (evalW A w x).length ≤ (progBoundsW w).outEnv.eval x.length ∧
      stepsW A w x ≤ (progBoundsW w).stepEnv.eval x.length ∧
      (queriesW A w x).length ≤ (progBoundsW w).qCountEnv.eval x.length ∧
      ∀ q ∈ queriesW A w x, q.length ≤ (progBoundsW w).qLenEnv.eval x.length := by
    cases w with
    | id => simp [progBoundsW, evalW, stepsW, queriesW]
    | const c => simp [progBoundsW, evalW, stepsW, queriesW]
    | fst e =>
      obtain ⟨ho, hs, hqc, hql⟩ := goW e A x
      exact ⟨Nat.le_trans (fstWord_length_le _) ho,
        by simp only [progBoundsW, stepsW, Nat.add_assoc]; exact PolyEnv.eval_add_le hs (PolyEnv.eval_add_const_le ho),
        hqc, hql⟩
    | snd e =>
      obtain ⟨ho, hs, hqc, hql⟩ := goW e A x
      exact ⟨Nat.le_trans (sndWord_length_le _) ho,
        by simp only [progBoundsW, stepsW, Nat.add_assoc]; exact PolyEnv.eval_add_le hs (PolyEnv.eval_add_const_le ho),
        hqc, hql⟩
    | evenBits e =>
      obtain ⟨ho, hs, hqc, hql⟩ := goW e A x
      exact ⟨Nat.le_trans (evenBits_length_le _) ho,
        by simp only [progBoundsW, stepsW, Nat.add_assoc]; exact PolyEnv.eval_add_le hs (PolyEnv.eval_add_const_le ho),
        hqc, hql⟩
    | normList e =>
      obtain ⟨ho, hs, hqc, hql⟩ := goW e A x
      exact ⟨Nat.le_trans (wordListEncode_decode_length_le _) ho,
        by simp only [progBoundsW, stepsW, Nat.add_assoc]; exact PolyEnv.eval_add_le hs (PolyEnv.eval_add_const_le ho),
        hqc, hql⟩
    | pair e₁ e₂ =>
      obtain ⟨ho₁, hs₁, hqc₁, hql₁⟩ := goW e₁ A x
      obtain ⟨ho₂, hs₂, hqc₂, hql₂⟩ := goW e₂ A x
      have hout : 2 * (evalW A e₁ x).length + ((evalW A e₂ x).length + 1) ≤
          (((PolyEnv.const 2).mul (progBoundsW e₁).outEnv).add
            ((progBoundsW e₂).outEnv.add (PolyEnv.const 1))).eval x.length :=
        PolyEnv.eval_add_le (PolyEnv.eval_const_mul_le 2 ho₁) (PolyEnv.eval_add_const_le ho₂)
      refine ⟨by simpa [progBoundsW, evalW, pairWord_length, Nat.add_assoc] using hout, ?_, ?_, fun q hq => ?_⟩
      · simp only [progBoundsW, stepsW]
        have hstep : stepsW A e₁ x + stepsW A e₂ x +
            (2 * (evalW A e₁ x).length + ((evalW A e₂ x).length + 1) + 1) ≤ _ :=
          PolyEnv.eval_add_le (PolyEnv.eval_add_le hs₁ hs₂) (PolyEnv.eval_add_const_le hout)
        omega
      · simp only [progBoundsW, queriesW, List.length_append]
        exact PolyEnv.eval_add_le hqc₁ hqc₂
      · simp only [queriesW, List.mem_append] at hq
        rcases hq with hq | hq
        · exact Nat.le_trans (hql₁ q hq) (PolyEnv.eval_le_add_left _ _ _)
        · exact Nat.le_trans (hql₂ q hq) (PolyEnv.eval_le_add_right _ _ _)
    | cons _ e =>
      obtain ⟨ho, hs, hqc, hql⟩ := goW e A x
      exact ⟨by simp only [progBoundsW, evalW, List.length_cons]; exact PolyEnv.eval_add_const_le ho,
        by simp only [progBoundsW, stepsW]; exact PolyEnv.eval_add_const_le hs, hqc, hql⟩
    | tail e =>
      obtain ⟨ho, hs, hqc, hql⟩ := goW e A x
      exact ⟨by simp only [progBoundsW, evalW, List.length_tail]; omega,
        by simp only [progBoundsW, stepsW]; exact PolyEnv.eval_add_const_le hs, hqc, hql⟩
    | append e₁ e₂ =>
      obtain ⟨ho₁, hs₁, hqc₁, hql₁⟩ := goW e₁ A x
      obtain ⟨ho₂, hs₂, hqc₂, hql₂⟩ := goW e₂ A x
      have hout := PolyEnv.eval_add_le ho₁ ho₂
      refine ⟨by simp only [progBoundsW, evalW, List.length_append]; exact hout, ?_, ?_, fun q hq => ?_⟩
      · simp only [progBoundsW, stepsW]
        have hstep := PolyEnv.eval_add_le (PolyEnv.eval_add_le hs₁ hs₂) (PolyEnv.eval_add_const_le hout)
        omega
      · simp only [progBoundsW, queriesW, List.length_append]
        exact PolyEnv.eval_add_le hqc₁ hqc₂
      · simp only [queriesW, List.mem_append] at hq
        rcases hq with hq | hq
        · exact Nat.le_trans (hql₁ q hq) (PolyEnv.eval_le_add_left _ _ _)
        · exact Nat.le_trans (hql₂ q hq) (PolyEnv.eval_le_add_right _ _ _)
    | takeLen e₁ e₂ =>
      obtain ⟨ho₁, hs₁, hqc₁, hql₁⟩ := goW e₁ A x
      obtain ⟨ho₂, hs₂, hqc₂, hql₂⟩ := goW e₂ A x
      refine ⟨by simp only [progBoundsW, evalW, List.length_take]; omega, ?_, ?_, fun q hq => ?_⟩
      · simp only [progBoundsW, stepsW]
        have hstep := PolyEnv.eval_add_le (PolyEnv.eval_add_le hs₁ hs₂) (PolyEnv.eval_add_const_le ho₂)
        omega
      · simp only [progBoundsW, queriesW, List.length_append]
        exact PolyEnv.eval_add_le hqc₁ hqc₂
      · simp only [queriesW, List.mem_append] at hq
        rcases hq with hq | hq
        · exact Nat.le_trans (hql₁ q hq) (PolyEnv.eval_le_add_left _ _ _)
        · exact Nat.le_trans (hql₂ q hq) (PolyEnv.eval_le_add_right _ _ _)
    | polyPad c k e =>
      obtain ⟨ho, hs, hqc, hql⟩ := goW e A x
      have hpad : c * ((evalW A e x).length + 1) ^ k ≤
          (PolyEnv.comp ⟨c, k⟩ (progBoundsW e).outEnv).eval x.length :=
        PolyEnv.eval_comp_mono_le (p := ⟨c, k⟩) ho
      exact ⟨by simpa [progBoundsW, evalW] using hpad,
        by simp only [progBoundsW, stepsW, Nat.add_assoc]
           exact PolyEnv.eval_add_le hs (PolyEnv.eval_add_const_le hpad),
        hqc, hql⟩
    | tallyPoolEnc c k e =>
      obtain ⟨ho, hs, hqc, hql⟩ := goW e A x
      have hm : c * ((evalW A e x).length + 1) ^ k ≤
          (PolyEnv.comp ⟨c, k⟩ (progBoundsW e).outEnv).eval x.length :=
        PolyEnv.eval_comp_mono_le (p := ⟨c, k⟩) ho
      have hlen : (c * ((evalW A e x).length + 1) ^ k + 1) *
          (2 * (c * ((evalW A e x).length + 1) ^ k) + 1) ≤
          (((PolyEnv.comp ⟨c, k⟩ (progBoundsW e).outEnv).add (PolyEnv.const 1)).mul
            (((PolyEnv.const 2).mul (PolyEnv.comp ⟨c, k⟩ (progBoundsW e).outEnv)).add
              (PolyEnv.const 1))).eval x.length :=
        PolyEnv.eval_mul_le (PolyEnv.eval_add_const_le hm)
          (PolyEnv.eval_add_const_le (PolyEnv.eval_const_mul_le 2 hm))
      exact ⟨by simp only [progBoundsW, evalW]; exact Nat.le_trans (wordListEncode_tallyPool_length_le _) hlen,
        by simp only [progBoundsW, stepsW, Nat.add_assoc]
           exact PolyEnv.eval_add_le hs (PolyEnv.eval_add_const_le hlen),
        hqc, hql⟩
    | zipCerts ep ea ec =>
      obtain ⟨hop, hsp, hqcp, hqlp⟩ := goW ep A x
      obtain ⟨hoa, hsa, hqca, hqla⟩ := goW ea A x
      obtain ⟨hoc, hsc, hqcc, hqlc⟩ := goW ec A x
      have hout : 2 * (evalW A ep x).length +
          (14 * (evalW A ea x).length + (2 * (evalW A ec x).length + 1)) ≤
          (((PolyEnv.const 2).mul (progBoundsW ep).outEnv).add
            (((PolyEnv.const 14).mul (progBoundsW ea).outEnv).add
              (((PolyEnv.const 2).mul (progBoundsW ec).outEnv).add (PolyEnv.const 1)))).eval x.length :=
        PolyEnv.eval_add_le (PolyEnv.eval_const_mul_le 2 hop)
          (PolyEnv.eval_add_le (PolyEnv.eval_const_mul_le 14 hoa)
            (PolyEnv.eval_add_const_le (PolyEnv.eval_const_mul_le 2 hoc)))
      refine ⟨?_, ?_, ?_, fun q hq => ?_⟩
      · simp only [progBoundsW, evalW]
        have := zipCertWord_length_le (evalW A ep x) (evalW A ea x) (evalW A ec x)
        omega
      · simp only [progBoundsW, stepsW]
        have hstep := PolyEnv.eval_add_le (PolyEnv.eval_add_le hsp (PolyEnv.eval_add_le hsa hsc))
          (PolyEnv.eval_add_const_le hout)
        omega
      · simp only [progBoundsW, queriesW, List.length_append]
        have hq := PolyEnv.eval_add_le hqcp (PolyEnv.eval_add_le hqca hqcc)
        omega
      · simp only [queriesW, List.mem_append] at hq
        rcases hq with (hq | hq) | hq
        · exact Nat.le_trans (hqlp q hq) (PolyEnv.eval_le_add_left _ _ _)
        · exact Nat.le_trans (hqla q hq) (Nat.le_trans (PolyEnv.eval_le_add_left _ _ _)
            (PolyEnv.eval_le_add_right _ _ _))
        · exact Nat.le_trans (hqlc q hq) (Nat.le_trans (PolyEnv.eval_le_add_right _ _ _)
            (PolyEnv.eval_le_add_right _ _ _))
    | ite c t f =>
      obtain ⟨hsc, hqcc, hqlc⟩ := goB c A x
      obtain ⟨hot, hst, hqct, hqlt⟩ := goW t A x
      obtain ⟨hof, hsf, hqcf, hqlf⟩ := goW f A x
      refine ⟨?_, ?_, ?_, fun q hq => ?_⟩
      · simp only [progBoundsW, evalW]
        split_ifs
        · exact Nat.le_trans hot (PolyEnv.eval_le_add_left _ _ _)
        · exact Nat.le_trans hof (PolyEnv.eval_le_add_right _ _ _)
      · simp only [progBoundsW, stepsW]
        have hbr : (if evalB A c x = true then stepsW A t x else stepsW A f x) ≤
            ((progBoundsW t).stepEnv.add (progBoundsW f).stepEnv).eval x.length := by
          split_ifs
          · exact Nat.le_trans hst (PolyEnv.eval_le_add_left _ _ _)
          · exact Nat.le_trans hsf (PolyEnv.eval_le_add_right _ _ _)
        have := PolyEnv.eval_add_le hsc (PolyEnv.eval_add_const_le hbr)
        omega
      · simp only [progBoundsW, queriesW, List.length_append]
        have hbr : (if evalB A c x = true then queriesW A t x else queriesW A f x).length ≤
            ((progBoundsW t).qCountEnv.add (progBoundsW f).qCountEnv).eval x.length := by
          split_ifs
          · exact Nat.le_trans hqct (PolyEnv.eval_le_add_left _ _ _)
          · exact Nat.le_trans hqcf (PolyEnv.eval_le_add_right _ _ _)
        exact PolyEnv.eval_add_le hqcc hbr
      · simp only [queriesW, List.mem_append] at hq
        rcases hq with hq | hq
        · exact Nat.le_trans (hqlc q hq) (PolyEnv.eval_le_add_left _ _ _)
        · split_ifs at hq
          · exact Nat.le_trans (hqlt q hq) (Nat.le_trans (PolyEnv.eval_le_add_left _ _ _)
              (PolyEnv.eval_le_add_right _ _ _))
          · exact Nat.le_trans (hqlf q hq) (Nat.le_trans (PolyEnv.eval_le_add_right _ _ _)
              (PolyEnv.eval_le_add_right _ _ _))
    | comp f g =>
      obtain ⟨hog, hsg, hqcg, hqlg⟩ := goW g A x
      obtain ⟨hof, hsf, hqcf, hqlf⟩ := goW f A (evalW A g x)
      refine ⟨by simp only [progBoundsW, evalW]; exact Nat.le_trans hof (PolyEnv.eval_comp_mono_le hog),
        ?_, ?_, fun q hq => ?_⟩
      · simp only [progBoundsW, stepsW, Nat.add_assoc]
        exact PolyEnv.eval_add_le hsg (PolyEnv.eval_add_const_le (Nat.le_trans hsf (PolyEnv.eval_comp_mono_le hog)))
      · simp only [progBoundsW, queriesW, List.length_append]
        exact PolyEnv.eval_add_le hqcg (Nat.le_trans hqcf (PolyEnv.eval_comp_mono_le hog))
      · simp only [queriesW, List.mem_append] at hq
        rcases hq with hq | hq
        · exact Nat.le_trans (hqlg q hq) (PolyEnv.eval_le_add_left _ _ _)
        · exact Nat.le_trans (Nat.le_trans (hqlf q hq) (PolyEnv.eval_comp_mono_le hog))
            (PolyEnv.eval_le_add_right _ _ _)
    | iter cnt base cap step =>
      obtain ⟨hoc, hsc, hqcc, hqlc⟩ := goW cnt A x
      obtain ⟨hob, hsb, hqcb, hqlb⟩ := goW base A x
      obtain ⟨hok, hsk, hqck, hqlk⟩ := goW cap A x
      let outE := (progBoundsW base).outEnv.add (progBoundsW cap).outEnv
      let argE := (PolyEnv.linear 2).add outE
      have hob' : (evalW A base x).length ≤ outE.eval x.length :=
        Nat.le_trans hob (PolyEnv.eval_le_add_left _ _ _)
      have hok' : (evalW A cap x).length ≤ outE.eval x.length :=
        Nat.le_trans hok (PolyEnv.eval_le_add_right _ _ _)
      have harg_le : ∀ acc, acc.length ≤ outE.eval x.length →
          (pairWord x acc).length ≤ argE.eval x.length := by
        intro acc hacc
        have h1 : 2 * (x.length + 1) + acc.length ≤ argE.eval x.length :=
          PolyEnv.eval_add_le (by simp [PolyEnv.eval_linear]) hacc
        simp only [pairWord_length]
        omega
      have hloop_s := iterLoopSteps_le (evalW A cnt x).length (evalW A cap x).length
        (outE.eval x.length) (((progBoundsW step).stepEnv.comp argE).eval x.length)
        (fun acc => evalW A step (pairWord x acc))
        (fun acc => stepsW A step (pairWord x acc))
        hok' (fun acc hacc => Nat.le_trans (goW step A (pairWord x acc)).2.1
          (PolyEnv.eval_comp_mono_le (harg_le acc hacc)))
        (evalW A base x) hob'
      have hloop_qc := iterLoopQueries_length_le (evalW A cnt x).length (evalW A cap x).length
        (outE.eval x.length) (((progBoundsW step).qCountEnv.comp argE).eval x.length)
        (fun acc => evalW A step (pairWord x acc))
        (fun acc => queriesW A step (pairWord x acc))
        hok' (fun acc hacc => Nat.le_trans (goW step A (pairWord x acc)).2.2.1
          (PolyEnv.eval_comp_mono_le (harg_le acc hacc)))
        (evalW A base x) hob'
      have hloop_ql := iterLoopQueries_mem_length_le (evalW A cnt x).length (evalW A cap x).length
        (outE.eval x.length) (((progBoundsW step).qLenEnv.comp argE).eval x.length)
        (fun acc => evalW A step (pairWord x acc))
        (fun acc => queriesW A step (pairWord x acc))
        hok' (fun acc hacc q hq => Nat.le_trans ((goW step A (pairWord x acc)).2.2.2 q hq)
          (PolyEnv.eval_comp_mono_le (harg_le acc hacc)))
        (evalW A base x) hob'
      refine ⟨?_, ?_, ?_, fun q hq => ?_⟩
      · simp only [progBoundsW, evalW]
        have := iterLoop_length_le (evalW A cnt x).length (evalW A cap x).length
          (fun acc => evalW A step (pairWord x acc)) (evalW A base x)
        dsimp only [outE] at hob' hok'
        omega
      · simp only [progBoundsW, stepsW]
        have hper : ((progBoundsW step).stepEnv.comp argE).eval x.length +
            ((evalW A cap x).length + 1) ≤
            (((progBoundsW step).stepEnv.comp argE).add
              ((progBoundsW cap).outEnv.add (PolyEnv.const 1))).eval x.length :=
          PolyEnv.eval_add_le (Nat.le_refl _) (PolyEnv.eval_add_const_le hok)
        have hls : iterLoopSteps (evalW A cnt x).length (evalW A cap x).length
            (fun acc => evalW A step (pairWord x acc))
            (fun acc => stepsW A step (pairWord x acc)) (evalW A base x) ≤ _ :=
          Nat.le_trans hloop_s (PolyEnv.eval_add_const_le
            (PolyEnv.eval_mul_le hoc (by omega)))
        have hall := PolyEnv.eval_add_le (PolyEnv.eval_add_le hsc (PolyEnv.eval_add_le hsb hsk)) hls
        dsimp only [argE, outE] at hall
        omega
      · simp only [progBoundsW, queriesW, List.length_append]
        have hqc := PolyEnv.eval_add_le (PolyEnv.eval_add_le hqcc (PolyEnv.eval_add_le hqcb hqck))
          (Nat.le_trans hloop_qc (PolyEnv.eval_mul_le hoc (Nat.le_refl _)))
        dsimp only [argE, outE] at hqc
        omega
      · simp only [queriesW, List.mem_append] at hq
        rcases hq with ((hq | hq) | hq) | hq
        · exact Nat.le_trans (hqlc q hq) (Nat.le_trans (PolyEnv.eval_le_add_left _ _ _)
            (PolyEnv.eval_le_add_left _ _ _))
        · exact Nat.le_trans (hqlb q hq) (Nat.le_trans (PolyEnv.eval_le_add_left _ _ _)
            (Nat.le_trans (PolyEnv.eval_le_add_right _ _ _) (PolyEnv.eval_le_add_left _ _ _)))
        · exact Nat.le_trans (hqlk q hq) (Nat.le_trans (PolyEnv.eval_le_add_right _ _ _)
            (Nat.le_trans (PolyEnv.eval_le_add_right _ _ _) (PolyEnv.eval_le_add_left _ _ _)))
        · exact Nat.le_trans (hloop_ql q hq) (PolyEnv.eval_le_add_right _ _ _)
    | mapOracleList g =>
      obtain ⟨hog, hsg, hqcg, hqlg⟩ := goW g A x
      have hdlen := wordListDecode_length_le (evalW A g x)
      refine ⟨by simp only [progBoundsW, evalW, List.length_map]; omega,
        by simp only [progBoundsW, stepsW, Nat.add_assoc]
           exact PolyEnv.eval_add_le hsg (PolyEnv.eval_add_const_le hog),
        by simp only [progBoundsW, queriesW, List.length_append]
           exact PolyEnv.eval_add_le hqcg (Nat.le_trans hdlen hog),
        fun q hq => ?_⟩
      simp only [queriesW, List.mem_append] at hq
      rcases hq with hq | hq
      · exact Nat.le_trans (hqlg q hq) (PolyEnv.eval_le_add_left _ _ _)
      · exact Nat.le_trans (Nat.le_trans (mem_wordListDecode_length_le hq) hog)
          (PolyEnv.eval_le_add_right _ _ _)
    | mapListEnv p env g =>
      obtain ⟨hoe, hse, hqce, hqle⟩ := goW env A x
      obtain ⟨hog, hsg, hqcg, hqlg⟩ := goW g A x
      let argE := ((PolyEnv.const 2).mul (progBoundsW env).outEnv).add
        ((progBoundsW g).outEnv.add (PolyEnv.const 1))
      let pStepAt := ((progBoundsB p).stepEnv.comp argE).add (PolyEnv.const 1)
      have hdlen : (wordListDecode (evalW A g x)).length ≤ (progBoundsW g).outEnv.eval x.length :=
        Nat.le_trans (wordListDecode_length_le _) hog
      have hpair_le : ∀ q ∈ wordListDecode (evalW A g x),
          (pairWord (evalW A env x) q).length ≤ argE.eval x.length := fun q hq => by
        have h1 := PolyEnv.eval_add_le (PolyEnv.eval_const_mul_le 2 hoe)
          (PolyEnv.eval_add_const_le (Nat.le_trans (mem_wordListDecode_length_le hq) hog))
        simp only [pairWord_length, argE]
        omega
      have hsum : ((wordListDecode (evalW A g x)).map
          (fun q => stepsB A p (pairWord (evalW A env x) q) + 1)).sum ≤
          ((progBoundsW g).outEnv.mul pStepAt).eval x.length :=
        Nat.le_trans (list_sum_map_le _ _ _ fun q hq =>
          PolyEnv.eval_add_const_le (Nat.le_trans (goB p A _).1 (PolyEnv.eval_comp_mono_le (hpair_le q hq))))
          (PolyEnv.eval_mul_le hdlen (Nat.le_refl _))
      have hflat : ((wordListDecode (evalW A g x)).flatMap
          (fun q => queriesB A p (pairWord (evalW A env x) q))).length ≤
          ((progBoundsW g).outEnv.mul ((progBoundsB p).qCountEnv.comp argE)).eval x.length :=
        Nat.le_trans (list_flatMap_length_le _ _ _ fun q hq =>
          Nat.le_trans (goB p A _).2.1 (PolyEnv.eval_comp_mono_le (hpair_le q hq)))
          (PolyEnv.eval_mul_le hdlen (Nat.le_refl _))
      refine ⟨by simp only [progBoundsW, evalW, List.length_map]; exact hdlen, ?_, ?_, fun q hq => ?_⟩
      · simp only [progBoundsW, stepsW]
        have hst := PolyEnv.eval_add_le (PolyEnv.eval_add_le hse hsg) (PolyEnv.eval_add_const_le hsum)
        dsimp only [pStepAt, argE] at hst
        omega
      · simp only [progBoundsW, queriesW, List.length_append]
        have hq := PolyEnv.eval_add_le (PolyEnv.eval_add_le hqce hqcg) hflat
        dsimp only [argE] at hq
        omega
      · simp only [queriesW, List.mem_append, List.mem_flatMap] at hq
        rcases hq with (hq | hq) | ⟨r, hr, hqr⟩
        · exact Nat.le_trans (hqle q hq) (Nat.le_trans (PolyEnv.eval_le_add_left _ _ _)
            (PolyEnv.eval_le_add_left _ _ _))
        · exact Nat.le_trans (hqlg q hq) (Nat.le_trans (PolyEnv.eval_le_add_right _ _ _)
            (PolyEnv.eval_le_add_left _ _ _))
        · exact Nat.le_trans (Nat.le_trans ((goB p A _).2.2 q hqr)
            (PolyEnv.eval_comp_mono_le (hpair_le r hr))) (PolyEnv.eval_le_add_right _ _ _)
  goB (p : OracleBoolProg) (A : Oracle) (x : Word) :
      stepsB A p x ≤ (progBoundsB p).stepEnv.eval x.length ∧
      (queriesB A p x).length ≤ (progBoundsB p).qCountEnv.eval x.length ∧
      ∀ q ∈ queriesB A p x, q.length ≤ (progBoundsB p).qLenEnv.eval x.length := by
    cases p with
    | bConst _ => simp [progBoundsB, stepsB, queriesB]
    | bNot q =>
      obtain ⟨hs, hqc, hql⟩ := goB q A x
      exact ⟨by simp only [progBoundsB, stepsB]; exact PolyEnv.eval_add_const_le hs, hqc, hql⟩
    | bAnd q r | bOr q r =>
      obtain ⟨hsq, hqcq, hqlq⟩ := goB q A x
      obtain ⟨hsr, hqcr, hqlr⟩ := goB r A x
      refine ⟨by simp only [progBoundsB, stepsB]; exact PolyEnv.eval_add_const_le (PolyEnv.eval_add_le hsq hsr),
        by simp only [progBoundsB, queriesB, List.length_append]; exact PolyEnv.eval_add_le hqcq hqcr,
        fun u hu => ?_⟩
      simp only [queriesB, List.mem_append] at hu
      rcases hu with hu | hu
      · exact Nat.le_trans (hqlq u hu) (PolyEnv.eval_le_add_left _ _ _)
      · exact Nat.le_trans (hqlr u hu) (PolyEnv.eval_le_add_right _ _ _)
    | bIte c t f =>
      obtain ⟨hsc, hqcc, hqlc⟩ := goB c A x
      obtain ⟨hst, hqct, hqlt⟩ := goB t A x
      obtain ⟨hsf, hqcf, hqlf⟩ := goB f A x
      refine ⟨?_, ?_, fun u hu => ?_⟩
      · simp only [progBoundsB, stepsB]
        have hbr : (if evalB A c x = true then stepsB A t x else stepsB A f x) ≤
            ((progBoundsB t).stepEnv.add (progBoundsB f).stepEnv).eval x.length := by
          split_ifs
          · exact Nat.le_trans hst (PolyEnv.eval_le_add_left _ _ _)
          · exact Nat.le_trans hsf (PolyEnv.eval_le_add_right _ _ _)
        have := PolyEnv.eval_add_le hsc (PolyEnv.eval_add_const_le hbr)
        omega
      · simp only [progBoundsB, queriesB, List.length_append]
        have hbr : (if evalB A c x = true then queriesB A t x else queriesB A f x).length ≤
            ((progBoundsB t).qCountEnv.add (progBoundsB f).qCountEnv).eval x.length := by
          split_ifs
          · exact Nat.le_trans hqct (PolyEnv.eval_le_add_left _ _ _)
          · exact Nat.le_trans hqcf (PolyEnv.eval_le_add_right _ _ _)
        exact PolyEnv.eval_add_le hqcc hbr
      · simp only [queriesB, List.mem_append] at hu
        rcases hu with hu | hu
        · exact Nat.le_trans (hqlc u hu) (PolyEnv.eval_le_add_left _ _ _)
        · split_ifs at hu
          · exact Nat.le_trans (hqlt u hu) (Nat.le_trans (PolyEnv.eval_le_add_left _ _ _)
              (PolyEnv.eval_le_add_right _ _ _))
          · exact Nat.le_trans (hqlf u hu) (Nat.le_trans (PolyEnv.eval_le_add_right _ _ _)
              (PolyEnv.eval_le_add_right _ _ _))
    | headIsTrue e | isEmpty e =>
      obtain ⟨_, hs, hqc, hql⟩ := goW e A x
      exact ⟨by simp only [progBoundsB, stepsB]; exact PolyEnv.eval_add_const_le hs, hqc, hql⟩
    | isTally e =>
      obtain ⟨ho, hs, hqc, hql⟩ := goW e A x
      exact ⟨by simp only [progBoundsB, stepsB, Nat.add_assoc]
                exact PolyEnv.eval_add_le hs (PolyEnv.eval_add_const_le ho),
        hqc, hql⟩
    | eqWord e₁ e₂ | leLen e₁ e₂ =>
      obtain ⟨ho₁, hs₁, hqc₁, hql₁⟩ := goW e₁ A x
      obtain ⟨ho₂, hs₂, hqc₂, hql₂⟩ := goW e₂ A x
      refine ⟨?_, by simp only [progBoundsB, queriesB, List.length_append]; exact PolyEnv.eval_add_le hqc₁ hqc₂,
        fun u hu => ?_⟩
      · simp only [progBoundsB, stepsB]
        have := PolyEnv.eval_add_le (PolyEnv.eval_add_le hs₁ hs₂)
          (PolyEnv.eval_add_const_le (PolyEnv.eval_add_le ho₁ ho₂))
        omega
      · simp only [queriesB, List.mem_append] at hu
        rcases hu with hu | hu
        · exact Nat.le_trans (hql₁ u hu) (PolyEnv.eval_le_add_left _ _ _)
        · exact Nat.le_trans (hql₂ u hu) (PolyEnv.eval_le_add_right _ _ _)
    | poolLookup ep ea eq =>
      obtain ⟨hop, hsp, hqcp, hqlp⟩ := goW ep A x
      obtain ⟨_, hsa, hqca, hqla⟩ := goW ea A x
      obtain ⟨hoq, hsq, hqcq, hqlq⟩ := goW eq A x
      refine ⟨?_, ?_, fun u hu => ?_⟩
      · simp only [progBoundsB, stepsB]
        have := PolyEnv.eval_add_le (PolyEnv.eval_add_le hsp (PolyEnv.eval_add_le hsa hsq))
          (PolyEnv.eval_add_const_le (PolyEnv.eval_add_le hop hoq))
        omega
      · simp only [progBoundsB, queriesB, List.length_append]
        have := PolyEnv.eval_add_le hqcp (PolyEnv.eval_add_le hqca hqcq)
        omega
      · simp only [queriesB, List.mem_append] at hu
        rcases hu with (hu | hu) | hu
        · exact Nat.le_trans (hqlp u hu) (PolyEnv.eval_le_add_left _ _ _)
        · exact Nat.le_trans (hqla u hu) (Nat.le_trans (PolyEnv.eval_le_add_left _ _ _)
            (PolyEnv.eval_le_add_right _ _ _))
        · exact Nat.le_trans (hqlq u hu) (Nat.le_trans (PolyEnv.eval_le_add_right _ _ _)
            (PolyEnv.eval_le_add_right _ _ _))
    | allListEnv p env g =>
      obtain ⟨hoe, hse, hqce, hqle⟩ := goW env A x
      obtain ⟨hog, hsg, hqcg, hqlg⟩ := goW g A x
      let argE := ((PolyEnv.const 2).mul (progBoundsW env).outEnv).add
        ((progBoundsW g).outEnv.add (PolyEnv.const 1))
      let pStepAt := ((progBoundsB p).stepEnv.comp argE).add (PolyEnv.const 1)
      have hdlen : (wordListDecode (evalW A g x)).length ≤ (progBoundsW g).outEnv.eval x.length :=
        Nat.le_trans (wordListDecode_length_le _) hog
      have hpair_le : ∀ q ∈ wordListDecode (evalW A g x),
          (pairWord (evalW A env x) q).length ≤ argE.eval x.length := fun q hq => by
        have h1 := PolyEnv.eval_add_le (PolyEnv.eval_const_mul_le 2 hoe)
          (PolyEnv.eval_add_const_le (Nat.le_trans (mem_wordListDecode_length_le hq) hog))
        simp only [pairWord_length, argE]
        omega
      have hsum : ((wordListDecode (evalW A g x)).map
          (fun q => stepsB A p (pairWord (evalW A env x) q) + 1)).sum ≤
          ((progBoundsW g).outEnv.mul pStepAt).eval x.length :=
        Nat.le_trans (list_sum_map_le _ _ _ fun q hq =>
          PolyEnv.eval_add_const_le (Nat.le_trans (goB p A _).1 (PolyEnv.eval_comp_mono_le (hpair_le q hq))))
          (PolyEnv.eval_mul_le hdlen (Nat.le_refl _))
      have hflat : ((wordListDecode (evalW A g x)).flatMap
          (fun q => queriesB A p (pairWord (evalW A env x) q))).length ≤
          ((progBoundsW g).outEnv.mul ((progBoundsB p).qCountEnv.comp argE)).eval x.length :=
        Nat.le_trans (list_flatMap_length_le _ _ _ fun q hq =>
          Nat.le_trans (goB p A _).2.1 (PolyEnv.eval_comp_mono_le (hpair_le q hq)))
          (PolyEnv.eval_mul_le hdlen (Nat.le_refl _))
      refine ⟨?_, ?_, fun q hq => ?_⟩
      · simp only [progBoundsB, stepsB]
        have hst := PolyEnv.eval_add_le (PolyEnv.eval_add_le hse hsg) (PolyEnv.eval_add_const_le hsum)
        dsimp only [pStepAt, argE] at hst
        omega
      · simp only [progBoundsB, queriesB, List.length_append]
        have hq := PolyEnv.eval_add_le (PolyEnv.eval_add_le hqce hqcg) hflat
        dsimp only [argE] at hq
        omega
      · simp only [queriesB, List.mem_append, List.mem_flatMap] at hq
        rcases hq with (hq | hq) | ⟨r, hr, hqr⟩
        · exact Nat.le_trans (hqle q hq) (Nat.le_trans (PolyEnv.eval_le_add_left _ _ _)
            (PolyEnv.eval_le_add_left _ _ _))
        · exact Nat.le_trans (hqlg q hq) (Nat.le_trans (PolyEnv.eval_le_add_right _ _ _)
            (PolyEnv.eval_le_add_left _ _ _))
        · exact Nat.le_trans (Nat.le_trans ((goB p A _).2.2 q hqr)
            (PolyEnv.eval_comp_mono_le (hpair_le r hr))) (PolyEnv.eval_le_add_right _ _ _)
    | query e =>
      obtain ⟨ho, hs, hqc, hql⟩ := goW e A x
      refine ⟨by simp only [progBoundsB, stepsB, Nat.add_assoc]
                 exact PolyEnv.eval_add_le hs (PolyEnv.eval_add_const_le ho),
        by simp only [progBoundsB, queriesB, List.length_append, List.length_singleton]
           exact PolyEnv.eval_add_const_le hqc,
        fun u hu => ?_⟩
      simp only [queriesB, List.mem_append, List.mem_singleton] at hu
      rcases hu with hu | rfl
      · exact Nat.le_trans (hql u hu) (PolyEnv.eval_le_add_left _ _ _)
      · exact Nat.le_trans ho (PolyEnv.eval_le_add_right _ _ _)
    | bComp q g =>
      obtain ⟨hog, hsg, hqcg, hqlg⟩ := goW g A x
      obtain ⟨hsq, hqcq, hqlq⟩ := goB q A (evalW A g x)
      refine ⟨by simp only [progBoundsB, stepsB, Nat.add_assoc]
                 exact PolyEnv.eval_add_le hsg
                   (PolyEnv.eval_add_const_le (Nat.le_trans hsq (PolyEnv.eval_comp_mono_le hog))),
        by simp only [progBoundsB, queriesB, List.length_append]
           exact PolyEnv.eval_add_le hqcg (Nat.le_trans hqcq (PolyEnv.eval_comp_mono_le hog)),
        fun u hu => ?_⟩
      simp only [queriesB, List.mem_append] at hu
      rcases hu with hu | hu
      · exact Nat.le_trans (hqlg u hu) (PolyEnv.eval_le_add_left _ _ _)
      · exact Nat.le_trans (Nat.le_trans (hqlq u hu) (PolyEnv.eval_comp_mono_le hog))
          (PolyEnv.eval_le_add_right _ _ _)

/-- Every `OracleBoolProg` runs in uniform polynomial time `RunsIn p A (fun n => c * (n + 1) ^ k)`
and makes polynomially many queries of polynomial length across ALL oracles `A`. -/
theorem oracleBoolProg_runsIn_poly (p : OracleBoolProg) :
    ∃ c k : Nat, ∀ A : Oracle,
      RunsIn p A (fun n => c * (n + 1) ^ k) ∧
      (∀ x : Word, (queriesB A p x).length ≤ c * (x.length + 1) ^ k) ∧
      (∀ x : Word, ∀ q ∈ queriesB A p x, q.length ≤ c * (x.length + 1) ^ k) := by
  let b := progBoundsB p
  let E := b.stepEnv.add (b.qCountEnv.add b.qLenEnv)
  refine ⟨E.coeff, E.deg, fun A => ⟨fun x => ?_, fun x => ?_, fun x q hq => ?_⟩⟩
  · exact Nat.le_trans (oracleProg_poly_bounds_sound.2 p A x).1
      (PolyEnv.eval_le_add_left b.stepEnv (b.qCountEnv.add b.qLenEnv) x.length)
  · exact Nat.le_trans (oracleProg_poly_bounds_sound.2 p A x).2.1
      (Nat.le_trans (PolyEnv.eval_le_add_left b.qCountEnv b.qLenEnv x.length)
        (PolyEnv.eval_le_add_right b.stepEnv (b.qCountEnv.add b.qLenEnv) x.length))
  · exact Nat.le_trans ((oracleProg_poly_bounds_sound.2 p A x).2.2 q hq)
      (Nat.le_trans (PolyEnv.eval_le_add_right b.qCountEnv b.qLenEnv x.length)
        (PolyEnv.eval_le_add_right b.stepEnv (b.qCountEnv.add b.qLenEnv) x.length))

mutual
  /-- Inlines an oracle-deciding program `pA` throughout an `OracleWordProg`. -/
  def inlineOracleW (pA : OracleBoolProg) : OracleWordProg → OracleWordProg
    | .id => .id
    | .const w => .const w
    | .fst e => .fst (inlineOracleW pA e)
    | .snd e => .snd (inlineOracleW pA e)
    | .pair e₁ e₂ => .pair (inlineOracleW pA e₁) (inlineOracleW pA e₂)
    | .cons b e => .cons b (inlineOracleW pA e)
    | .tail e => .tail (inlineOracleW pA e)
    | .evenBits e => .evenBits (inlineOracleW pA e)
    | .append e₁ e₂ => .append (inlineOracleW pA e₁) (inlineOracleW pA e₂)
    | .takeLen e₁ e₂ => .takeLen (inlineOracleW pA e₁) (inlineOracleW pA e₂)
    | .normList e => .normList (inlineOracleW pA e)
    | .polyPad c k e => .polyPad c k (inlineOracleW pA e)
    | .tallyPoolEnc c k e => .tallyPoolEnc c k (inlineOracleW pA e)
    | .zipCerts ep ea ec =>
      .zipCerts (inlineOracleW pA ep) (inlineOracleW pA ea) (inlineOracleW pA ec)
    | .ite c t f => .ite (inlineOracleB pA c) (inlineOracleW pA t) (inlineOracleW pA f)
    | .comp f g => .comp (inlineOracleW pA f) (inlineOracleW pA g)
    | .iter cnt base cap step =>
      .iter (inlineOracleW pA cnt) (inlineOracleW pA base)
        (inlineOracleW pA cap) (inlineOracleW pA step)
    | .mapOracleList g => .mapListEnv (.bComp pA (.snd .id)) (.const []) (inlineOracleW pA g)
    | .mapListEnv p env g =>
      .mapListEnv (inlineOracleB pA p) (inlineOracleW pA env) (inlineOracleW pA g)

  /-- Inlines an oracle-deciding program `pA` throughout an `OracleBoolProg`. -/
  def inlineOracleB (pA : OracleBoolProg) : OracleBoolProg → OracleBoolProg
    | .bConst b => .bConst b
    | .bNot p => .bNot (inlineOracleB pA p)
    | .bAnd p q => .bAnd (inlineOracleB pA p) (inlineOracleB pA q)
    | .bOr p q => .bOr (inlineOracleB pA p) (inlineOracleB pA q)
    | .bIte c t f => .bIte (inlineOracleB pA c) (inlineOracleB pA t) (inlineOracleB pA f)
    | .headIsTrue e => .headIsTrue (inlineOracleW pA e)
    | .isEmpty e => .isEmpty (inlineOracleW pA e)
    | .isTally e => .isTally (inlineOracleW pA e)
    | .eqWord e₁ e₂ => .eqWord (inlineOracleW pA e₁) (inlineOracleW pA e₂)
    | .leLen e₁ e₂ => .leLen (inlineOracleW pA e₁) (inlineOracleW pA e₂)
    | .poolLookup ep ea eq =>
      .poolLookup (inlineOracleW pA ep) (inlineOracleW pA ea) (inlineOracleW pA eq)
    | .allListEnv p env g =>
      .allListEnv (inlineOracleB pA p) (inlineOracleW pA env) (inlineOracleW pA g)
    | .query e => .bComp pA (inlineOracleW pA e)
    | .bComp p g => .bComp (inlineOracleB pA p) (inlineOracleW pA g)
end

/-- `inlineOracleW` and `inlineOracleB` produce oracle-free programs whenever `pA` is oracle-free. -/
theorem isOracleFree_inlineOracle (pA : OracleBoolProg) (hpA : IsOracleFreeB pA = true) :
    (∀ w, IsOracleFreeW (inlineOracleW pA w) = true) ∧
    (∀ p, IsOracleFreeB (inlineOracleB pA p) = true) := ⟨goW, goB⟩
where
  goW (w : OracleWordProg) : IsOracleFreeW (inlineOracleW pA w) = true := by
    cases w with
    | id | const _ => rfl
    | fst e | snd e | cons _ e | tail e | evenBits e | normList e
      | polyPad _ _ e | tallyPoolEnc _ _ e => exact goW e
    | pair e₁ e₂ | append e₁ e₂ | takeLen e₁ e₂ | comp e₁ e₂ =>
      simp [inlineOracleW, IsOracleFreeW, goW e₁, goW e₂]
    | zipCerts ep ea ec =>
      simp [inlineOracleW, IsOracleFreeW, goW ep, goW ea, goW ec]
    | ite c t f =>
      simp [inlineOracleW, IsOracleFreeW, goB c, goW t, goW f]
    | iter cnt base cap step =>
      simp [inlineOracleW, IsOracleFreeW, goW cnt, goW base, goW cap, goW step]
    | mapOracleList g =>
      simp [inlineOracleW, IsOracleFreeW, IsOracleFreeB, hpA, goW g]
    | mapListEnv p env g =>
      simp [inlineOracleW, IsOracleFreeW, goB p, goW env, goW g]
  goB (p : OracleBoolProg) : IsOracleFreeB (inlineOracleB pA p) = true := by
    cases p with
    | bConst _ => rfl
    | bNot p => exact goB p
    | bAnd p q | bOr p q => simp [inlineOracleB, IsOracleFreeB, goB p, goB q]
    | bIte c t f => simp [inlineOracleB, IsOracleFreeB, goB c, goB t, goB f]
    | headIsTrue e | isEmpty e | isTally e => exact goW e
    | eqWord e₁ e₂ | leLen e₁ e₂ => simp [inlineOracleB, IsOracleFreeB, goW e₁, goW e₂]
    | poolLookup ep ea eq => simp [inlineOracleB, IsOracleFreeB, goW ep, goW ea, goW eq]
    | allListEnv p env g => simp [inlineOracleB, IsOracleFreeB, goB p, goW env, goW g]
    | query e => simp [inlineOracleB, IsOracleFreeB, hpA, goW e]
    | bComp p g => simp [inlineOracleB, IsOracleFreeB, goB p, goW g]

/-- Soundness of oracle inlining: if `pA` decides `A` under `emptyOracle`, then `inlineOracleB pA p`
evaluates identically under `emptyOracle` to `evalB A p`. -/
theorem eval_inlineOracle {A : Oracle} {pA : OracleBoolProg}
    (hdec : ∀ q : Word, evalB emptyOracle pA q = A q) :
    (∀ w x, evalW emptyOracle (inlineOracleW pA w) x = evalW A w x) ∧
    (∀ p x, evalB emptyOracle (inlineOracleB pA p) x = evalB A p x) := ⟨goW, goB⟩
where
  goW (w : OracleWordProg) (x : Word) :
      evalW emptyOracle (inlineOracleW pA w) x = evalW A w x := by
    cases w with
    | id | const _ => rfl
    | fst e | snd e | cons _ e | tail e | evenBits e | normList e
      | polyPad _ _ e | tallyPoolEnc _ _ e =>
      simp [inlineOracleW, evalW, goW e x]
    | pair e₁ e₂ | append e₁ e₂ | takeLen e₁ e₂ =>
      simp [inlineOracleW, evalW, goW e₁ x, goW e₂ x]
    | zipCerts ep ea ec =>
      simp [inlineOracleW, evalW, goW ep x, goW ea x, goW ec x]
    | ite c t f =>
      simp [inlineOracleW, evalW, goB c x, goW t x, goW f x]
    | comp f g =>
      simp [inlineOracleW, evalW, goW g x, goW f (evalW A g x)]
    | iter cnt base cap step =>
      have hloop : ∀ n capLen acc,
          iterLoop n capLen (fun a => evalW emptyOracle (inlineOracleW pA step) (pairWord x a)) acc =
          iterLoop n capLen (fun a => evalW A step (pairWord x a)) acc := by
        intro n capLen
        induction n with
        | zero => intro _; rfl
        | succ n ih => intro acc; simp [iterLoop, goW step (pairWord x acc), ih]
      simp [inlineOracleW, evalW, goW cnt x, goW base x, goW cap x, hloop]
    | mapOracleList g =>
      simp only [inlineOracleW, evalW, evalB, sndWord_pairWord, goW g x]
      exact List.map_congr_left (fun q _ => hdec q)
    | mapListEnv p env g =>
      simp only [inlineOracleW, evalW, goW env x, goW g x]
      exact List.map_congr_left (fun q _ => goB p (pairWord (evalW A env x) q))
  goB (p : OracleBoolProg) (x : Word) :
      evalB emptyOracle (inlineOracleB pA p) x = evalB A p x := by
    cases p with
    | bConst _ => rfl
    | bNot p => simp [inlineOracleB, evalB, goB p x]
    | bAnd p q | bOr p q => simp [inlineOracleB, evalB, goB p x, goB q x]
    | bIte c t f => simp [inlineOracleB, evalB, goB c x, goB t x, goB f x]
    | headIsTrue e | isEmpty e | isTally e => simp [inlineOracleB, evalB, goW e x]
    | eqWord e₁ e₂ | leLen e₁ e₂ => simp [inlineOracleB, evalB, goW e₁ x, goW e₂ x]
    | poolLookup ep ea eq => simp [inlineOracleB, evalB, goW ep x, goW ea x, goW eq x]
    | allListEnv p env g =>
      simp only [inlineOracleB, evalB, goW env x, goW g x]
      have hall : ∀ qs : List Word,
          qs.all (fun q => evalB emptyOracle (inlineOracleB pA p) (pairWord (evalW A env x) q)) =
          qs.all (fun q => evalB A p (pairWord (evalW A env x) q)) := by
        intro qs; induction qs with
        | nil => rfl
        | cons q rest ih => simp [goB p (pairWord (evalW A env x) q), ih]
      exact hall _
    | query e => simp [inlineOracleB, evalB, goW e x, hdec]
    | bComp p g => simp [inlineOracleB, evalB, goW g x, goB p (evalW A g x)]

mutual
  /-- Syntactic oracle-pool substitution for `OracleWordProg`: transforms a program taking `u`
  into an oracle-free program taking `pairWord (pairWord poolEnc ansBits) u`, answering every
  oracle query via `poolLookup`. -/
  def substPoolW : OracleWordProg → OracleWordProg
    | .id => .snd .id
    | .const w => .const w
    | .fst e => .fst (substPoolW e)
    | .snd e => .snd (substPoolW e)
    | .pair e₁ e₂ => .pair (substPoolW e₁) (substPoolW e₂)
    | .cons b e => .cons b (substPoolW e)
    | .tail e => .tail (substPoolW e)
    | .evenBits e => .evenBits (substPoolW e)
    | .append e₁ e₂ => .append (substPoolW e₁) (substPoolW e₂)
    | .takeLen e₁ e₂ => .takeLen (substPoolW e₁) (substPoolW e₂)
    | .normList e => .normList (substPoolW e)
    | .polyPad c k e => .polyPad c k (substPoolW e)
    | .tallyPoolEnc c k e => .tallyPoolEnc c k (substPoolW e)
    | .zipCerts ep ea ec => .zipCerts (substPoolW ep) (substPoolW ea) (substPoolW ec)
    | .ite c t f => .ite (substPoolB c) (substPoolW t) (substPoolW f)
    | .comp f g => .comp (substPoolW f) (.pair (.fst .id) (substPoolW g))
    | .iter cnt base cap step =>
      .iter (substPoolW cnt) (substPoolW base) (substPoolW cap)
        (.comp (substPoolW step)
          (.pair (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd .id))))
    | .mapOracleList g =>
      .mapListEnv
        (.poolLookup (.fst (.fst .id)) (.snd (.fst .id)) (.snd .id))
        (.fst .id) (substPoolW g)
    | .mapListEnv p env g =>
      .mapListEnv
        (.bComp (substPoolB p)
          (.pair (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd .id))))
        (.pair (.fst .id) (substPoolW env)) (substPoolW g)

  /-- Syntactic oracle-pool substitution for `OracleBoolProg`. -/
  def substPoolB : OracleBoolProg → OracleBoolProg
    | .bConst b => .bConst b
    | .bNot p => .bNot (substPoolB p)
    | .bAnd p q => .bAnd (substPoolB p) (substPoolB q)
    | .bOr p q => .bOr (substPoolB p) (substPoolB q)
    | .bIte c t f => .bIte (substPoolB c) (substPoolB t) (substPoolB f)
    | .headIsTrue e => .headIsTrue (substPoolW e)
    | .isEmpty e => .isEmpty (substPoolW e)
    | .isTally e => .isTally (substPoolW e)
    | .eqWord e₁ e₂ => .eqWord (substPoolW e₁) (substPoolW e₂)
    | .leLen e₁ e₂ => .leLen (substPoolW e₁) (substPoolW e₂)
    | .poolLookup ep ea eq => .poolLookup (substPoolW ep) (substPoolW ea) (substPoolW eq)
    | .allListEnv p env g =>
      .allListEnv
        (.bComp (substPoolB p)
          (.pair (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd .id))))
        (.pair (.fst .id) (substPoolW env)) (substPoolW g)
    | .query e => .poolLookup (.fst (.fst .id)) (.snd (.fst .id)) (substPoolW e)
    | .bComp p g => .bComp (substPoolB p) (.pair (.fst .id) (substPoolW g))
end

/-- `substPoolW` and `substPoolB` always produce syntactically oracle-free programs. -/
theorem isOracleFree_substPool :
    (∀ w, IsOracleFreeW (substPoolW w) = true) ∧
    (∀ p, IsOracleFreeB (substPoolB p) = true) := ⟨goW, goB⟩
where
  goW (w : OracleWordProg) : IsOracleFreeW (substPoolW w) = true := by
    cases w with
    | id | const _ => rfl
    | fst e | snd e | cons _ e | tail e | evenBits e | normList e
      | polyPad _ _ e | tallyPoolEnc _ _ e => exact goW e
    | pair e₁ e₂ | append e₁ e₂ | takeLen e₁ e₂ =>
      simp [substPoolW, IsOracleFreeW, goW e₁, goW e₂]
    | zipCerts ep ea ec =>
      simp [substPoolW, IsOracleFreeW, goW ep, goW ea, goW ec]
    | ite c t f =>
      simp [substPoolW, IsOracleFreeW, goB c, goW t, goW f]
    | comp f g =>
      simp [substPoolW, IsOracleFreeW, goW f, goW g]
    | iter cnt base cap step =>
      simp [substPoolW, IsOracleFreeW, goW cnt, goW base, goW cap, goW step]
    | mapOracleList g =>
      simp [substPoolW, IsOracleFreeW, IsOracleFreeB, goW g]
    | mapListEnv p env g =>
      simp [substPoolW, IsOracleFreeW, IsOracleFreeB, goB p, goW env, goW g]
  goB (p : OracleBoolProg) : IsOracleFreeB (substPoolB p) = true := by
    cases p with
    | bConst _ => rfl
    | bNot p => exact goB p
    | bAnd p q | bOr p q => simp [substPoolB, IsOracleFreeB, goB p, goB q]
    | bIte c t f => simp [substPoolB, IsOracleFreeB, goB c, goB t, goB f]
    | headIsTrue e | isEmpty e | isTally e => exact goW e
    | eqWord e₁ e₂ | leLen e₁ e₂ => simp [substPoolB, IsOracleFreeB, goW e₁, goW e₂]
    | poolLookup ep ea eq => simp [substPoolB, IsOracleFreeB, goW ep, goW ea, goW eq]
    | allListEnv p env g =>
      simp [substPoolB, IsOracleFreeB, IsOracleFreeW, goB p, goW env, goW g]
    | query e => simp [substPoolB, IsOracleFreeB, IsOracleFreeW, goW e]
    | bComp p g => simp [substPoolB, IsOracleFreeB, IsOracleFreeW, goB p, goW g]

/-- Soundness of `substPoolW` / `substPoolB`: whenever the table `(poolEnc, ansBits)` agrees with
oracle `A` on every query issued during execution on `u`, `substPool` evaluates identically under
`emptyOracle` to `eval` under `A`. -/
theorem eval_substPool_eq {A : Oracle} {poolEnc ansBits : Word} :
    (∀ (w : OracleWordProg) (u : Word),
      (∀ q ∈ queriesW A w u, poolLookupList (wordListDecode poolEnc) ansBits q = A q) →
        evalW emptyOracle (substPoolW w) (pairWord (pairWord poolEnc ansBits) u) = evalW A w u) ∧
    (∀ (p : OracleBoolProg) (u : Word),
      (∀ q ∈ queriesB A p u, poolLookupList (wordListDecode poolEnc) ansBits q = A q) →
        evalB emptyOracle (substPoolB p) (pairWord (pairWord poolEnc ansBits) u) = evalB A p u) :=
  ⟨goW, goB⟩
where
  goW (w : OracleWordProg) (u : Word)
      (h : ∀ q ∈ queriesW A w u, poolLookupList (wordListDecode poolEnc) ansBits q = A q) :
      evalW emptyOracle (substPoolW w) (pairWord (pairWord poolEnc ansBits) u) = evalW A w u := by
    cases w with
    | id => simp [substPoolW, evalW]
    | const _ => rfl
    | fst e | snd e | cons _ e | tail e | evenBits e | normList e
      | polyPad _ _ e | tallyPoolEnc _ _ e =>
      simp [substPoolW, evalW, goW e u h]
    | pair e₁ e₂ | append e₁ e₂ | takeLen e₁ e₂ =>
      simp [substPoolW, evalW,
        goW e₁ u (fun q hq => h q (by simp [queriesW, hq])),
        goW e₂ u (fun q hq => h q (by simp [queriesW, hq]))]
    | zipCerts ep ea ec =>
      simp [substPoolW, evalW,
        goW ep u (fun q hq => h q (by simp [queriesW, hq])),
        goW ea u (fun q hq => h q (by simp [queriesW, hq])),
        goW ec u (fun q hq => h q (by simp [queriesW, hq]))]
    | ite c t f =>
      have hc := goB c u (fun q hq => h q (by simp [queriesW, hq]))
      cases hval : evalB A c u
      · have hf := goW f u (fun q hq => h q (by simp [queriesW, hval, hq]))
        simp [substPoolW, evalW, hc, hval, hf]
      · have ht := goW t u (fun q hq => h q (by simp [queriesW, hval, hq]))
        simp [substPoolW, evalW, hc, hval, ht]
    | comp f g =>
      have hg := goW g u (fun q hq => h q (by simp [queriesW, hq]))
      have hf := goW f (evalW A g u) (fun q hq => h q (by simp [queriesW, hq]))
      simp [substPoolW, evalW, hg, hf]
    | iter cnt base cap step =>
      have hcnt := goW cnt u (fun q hq => h q (by simp [queriesW, hq]))
      have hbase := goW base u (fun q hq => h q (by simp [queriesW, hq]))
      have hcap := goW cap u (fun q hq => h q (by simp [queriesW, hq]))
      have hrem : ∀ q ∈ iterLoopQueries (evalW A cnt u).length (evalW A cap u).length
          (fun acc => evalW A step (pairWord u acc))
          (fun acc => queriesW A step (pairWord u acc))
          (evalW A base u),
          poolLookupList (wordListDecode poolEnc) ansBits q = A q :=
        fun q hq => h q (by simp [queriesW, hq])
      have hloop : ∀ n capLen acc,
          (∀ q ∈ iterLoopQueries n capLen (fun a => evalW A step (pairWord u a))
            (fun a => queriesW A step (pairWord u a)) acc,
            poolLookupList (wordListDecode poolEnc) ansBits q = A q) →
          iterLoop n capLen
            (fun a => evalW emptyOracle (substPoolW step)
              (pairWord (pairWord poolEnc ansBits) (pairWord u a))) acc =
          iterLoop n capLen (fun a => evalW A step (pairWord u a)) acc := by
        intro n capLen
        induction n with
        | zero => intro _ _; rfl
        | succ n ih =>
          intro acc hacc
          have hs := goW step (pairWord u acc)
            (fun q hq => hacc q (by simp [iterLoopQueries, hq]))
          have hl := ih ((evalW A step (pairWord u acc)).take capLen)
            (fun q hq => hacc q (by simp [iterLoopQueries, hq]))
          simp [iterLoop, hs, hl]
      simp only [substPoolW, evalW, fstWord_pairWord, sndWord_pairWord, hcnt, hbase, hcap]
      exact hloop _ _ _ hrem
    | mapOracleList g =>
      have hg := goW g u (fun q hq => h q (by simp [queriesW, hq]))
      simp only [substPoolW, evalW, evalB, fstWord_pairWord, sndWord_pairWord, hg]
      exact List.map_congr_left (fun q hq => h q (by simp [queriesW, hq]))
    | mapListEnv p ev g =>
      have hev := goW ev u (fun q hq => h q (by simp [queriesW, hq]))
      have hg := goW g u (fun q hq => h q (by simp [queriesW, hq]))
      simp only [substPoolW, evalW, evalB, fstWord_pairWord, sndWord_pairWord, hev, hg]
      apply List.map_congr_left
      intro q hq
      exact goB p (pairWord (evalW A ev u) q) (fun r hr => h r (by
        simp only [queriesW, List.mem_append, List.mem_flatMap]
        exact Or.inr ⟨q, hq, hr⟩))
  goB (p : OracleBoolProg) (u : Word)
      (h : ∀ q ∈ queriesB A p u, poolLookupList (wordListDecode poolEnc) ansBits q = A q) :
      evalB emptyOracle (substPoolB p) (pairWord (pairWord poolEnc ansBits) u) = evalB A p u := by
    cases p with
    | bConst _ => rfl
    | bNot p => simp [substPoolB, evalB, goB p u h]
    | bAnd p q | bOr p q =>
      simp [substPoolB, evalB,
        goB p u (fun r hr => h r (by simp [queriesB, hr])),
        goB q u (fun r hr => h r (by simp [queriesB, hr]))]
    | bIte c t f =>
      have hc := goB c u (fun r hr => h r (by simp [queriesB, hr]))
      cases hval : evalB A c u
      · have hf := goB f u (fun r hr => h r (by simp [queriesB, hval, hr]))
        simp [substPoolB, evalB, hc, hval, hf]
      · have ht := goB t u (fun r hr => h r (by simp [queriesB, hval, hr]))
        simp [substPoolB, evalB, hc, hval, ht]
    | headIsTrue e | isEmpty e | isTally e =>
      simp [substPoolB, evalB, goW e u h]
    | eqWord e₁ e₂ | leLen e₁ e₂ =>
      simp [substPoolB, evalB,
        goW e₁ u (fun r hr => h r (by simp [queriesB, hr])),
        goW e₂ u (fun r hr => h r (by simp [queriesB, hr]))]
    | poolLookup ep ea eq =>
      simp [substPoolB, evalB,
        goW ep u (fun r hr => h r (by simp [queriesB, hr])),
        goW ea u (fun r hr => h r (by simp [queriesB, hr])),
        goW eq u (fun r hr => h r (by simp [queriesB, hr]))]
    | allListEnv p ev g =>
      have hev := goW ev u (fun r hr => h r (by simp [queriesB, hr]))
      have hg := goW g u (fun r hr => h r (by simp [queriesB, hr]))
      simp only [substPoolB, evalB, evalW, fstWord_pairWord, sndWord_pairWord, hev, hg]
      have hall : ∀ qs : List Word,
          (∀ q ∈ qs, evalB emptyOracle (substPoolB p)
              (pairWord (pairWord poolEnc ansBits) (pairWord (evalW A ev u) q)) =
            evalB A p (pairWord (evalW A ev u) q)) →
          qs.all (fun q => evalB emptyOracle (substPoolB p)
            (pairWord (pairWord poolEnc ansBits) (pairWord (evalW A ev u) q))) =
          qs.all (fun q => evalB A p (pairWord (evalW A ev u) q)) := by
        intro qs hqs
        induction qs with
        | nil => rfl
        | cons q rest ih =>
          simp [hqs q (List.Mem.head _), ih (fun r hr => hqs r (List.Mem.tail _ hr))]
      exact hall _ (fun q hq => goB p (pairWord (evalW A ev u) q) (fun r hr => h r (by
        simp only [queriesB, List.mem_append, List.mem_flatMap]
        exact Or.inr ⟨q, hq, hr⟩)))
    | query e =>
      have he := goW e u (fun r hr => h r (by simp [queriesB, hr]))
      have htop := h (evalW A e u) (by simp [queriesB])
      simp [substPoolB, evalB, evalW, fstWord_pairWord, sndWord_pairWord, he, htop]
    | bComp p g =>
      have hg := goW g u (fun r hr => h r (by simp [queriesB, hr]))
      have hp := goB p (evalW A g u) (fun r hr => h r (by simp [queriesB, hr]))
      simp [substPoolB, evalB, evalW, fstWord_pairWord, hg, hp]

private theorem iterLoop_collect_iter
    (step g_step : OracleWordProg) (A : Oracle) (x : Word) (capA capLen M B : Nat)
    (hcapA : capA ≤ M)
    (hstep : ∀ acc : Word, acc.length ≤ M →
      ∃ rs : List Word,
        evalW A g_step (pairWord x acc) = wordListEncode rs ∧
        (∀ q ∈ queriesW A step (pairWord x acc), q ∈ rs) ∧
        (wordListEncode rs).length ≤ B) :
    ∀ (n : Nat) (acc : Word) (done : List Word),
      acc.length ≤ M →
      (wordListEncode done).length + n * B + 2 * M + 1 ≤ capLen →
      ∃ qs : List Word,
        iterLoop n capLen
          (fun st =>
            pairWord
              ((evalW A step (pairWord x (fstWord st))).take capA)
              (sndWord st ++ evalW A g_step (pairWord x (fstWord st))))
          (pairWord acc (wordListEncode done)) =
        pairWord
          (iterLoop n capA (fun a => evalW A step (pairWord x a)) acc)
          (wordListEncode (done ++ qs)) ∧
        ∀ q ∈ iterLoopQueries n capA
          (fun a => evalW A step (pairWord x a))
          (fun a => queriesW A step (pairWord x a)) acc, q ∈ qs := by
  intro n
  induction n with
  | zero =>
    intro acc done _ _
    exact ⟨[], by simp [iterLoop], by simp [iterLoopQueries]⟩
  | succ n ih =>
    intro acc done hacc hbudg
    obtain ⟨rs, hrs, hqrs, hlen_rs⟩ := hstep acc hacc
    set acc' := (evalW A step (pairWord x acc)).take capA
    have hacc' : acc'.length ≤ M := Nat.le_trans (by simp [acc']) hcapA
    have happ : wordListEncode done ++ evalW A g_step (pairWord x acc) =
        wordListEncode (done ++ rs) := by
      rw [hrs, wordListEncode_append]
    have hmul : (n + 1) * B = n * B + B := by ring
    have hlen_done' : (wordListEncode (done ++ rs)).length =
        (wordListEncode done).length + (wordListEncode rs).length := by
      rw [wordListEncode_append, List.length_append]
    have hfit : (pairWord acc' (wordListEncode (done ++ rs))).length ≤ capLen := by
      simp only [pairWord_length]
      omega
    have hbudg' : (wordListEncode (done ++ rs)).length + n * B + 2 * M + 1 ≤ capLen := by
      omega
    obtain ⟨qs', hloop, hq'⟩ := ih acc' (done ++ rs) hacc' hbudg'
    refine ⟨rs ++ qs', ?_, ?_⟩
    · simp only [iterLoop, fstWord_pairWord, sndWord_pairWord, happ]
      rw [List.take_of_length_le hfit, hloop, List.append_assoc]
    · intro q hq
      simp only [iterLoopQueries, List.mem_append] at hq ⊢
      rcases hq with hq | hq
      · exact Or.inl (hqrs q hq)
      · exact Or.inr (hq' q hq)

private theorem iterLoop_collect_list
    (p : OracleBoolProg) (g_p : OracleWordProg) (A : Oracle) (ev : Word) (capLen B : Nat) :
    ∀ (n : Nat) (cur done : List Word),
      cur.length ≤ n →
      2 * (wordListEncode cur).length + (wordListEncode done).length + cur.length * B + 1 ≤
        capLen →
      (∀ q ∈ cur, ∃ rs : List Word,
        evalW A g_p (pairWord ev q) = wordListEncode rs ∧
        (∀ r ∈ queriesB A p (pairWord ev q), r ∈ rs) ∧
        (wordListEncode rs).length ≤ B) →
      ∃ (restOut : Word) (qs : List Word),
        iterLoop n capLen
          (fun st =>
            if (fstWord st).isEmpty then st
            else pairWord (sndWord (fstWord st))
              (sndWord st ++ evalW A g_p (pairWord ev (fstWord (fstWord st)))))
          (pairWord (wordListEncode cur) (wordListEncode done)) =
        pairWord restOut (wordListEncode (done ++ qs)) ∧
        ∀ r ∈ cur.flatMap (fun q => queriesB A p (pairWord ev q)), r ∈ qs := by
  intro n
  induction n with
  | zero =>
    intro cur done hcur _ _
    have hnil : cur = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hcur)
    subst hnil
    exact ⟨[], [], by simp [iterLoop, wordListEncode], by simp⟩
  | succ n ih =>
    intro cur done hcur hbudg hvalid
    cases cur with
    | nil =>
      simp only [iterLoop, fstWord_pairWord, wordListEncode, List.isEmpty_nil, ↓reduceIte]
      have hfit : (pairWord [] (wordListEncode done)).length ≤ capLen := by
        simp only [wordListEncode, List.length_nil, Nat.mul_zero, Nat.zero_add] at hbudg
        simp only [pairWord_length, List.length_nil, Nat.mul_zero, Nat.zero_add]
        omega
      rw [List.take_of_length_le hfit]
      obtain ⟨restOut, qs, hloop, hq⟩ := ih [] done (Nat.zero_le n)
        (by simpa [wordListEncode] using hbudg) (by simp)
      exact ⟨restOut, qs, by simpa [wordListEncode] using hloop, by simp⟩
    | cons q rest =>
      have hne : (wordListEncode (q :: rest)).isEmpty = false := by
        simp [wordListEncode, pairWord, unary]
      obtain ⟨rs, hrs, hqrs, hlen_rs⟩ := hvalid q (List.Mem.head _)
      have happ : wordListEncode done ++ evalW A g_p (pairWord ev q) =
          wordListEncode (done ++ rs) := by
        rw [hrs, wordListEncode_append]
      have hlen_cur : (wordListEncode (q :: rest)).length =
          2 * q.length + (wordListEncode rest).length + 1 := by
        simp [wordListEncode, pairWord_length]
      have hlen_done' : (wordListEncode (done ++ rs)).length =
          (wordListEncode done).length + (wordListEncode rs).length := by
        rw [wordListEncode_append, List.length_append]
      have hmul : (q :: rest).length * B = rest.length * B + B := by
        simp only [List.length_cons]
        ring
      have hfit : (pairWord (wordListEncode rest) (wordListEncode (done ++ rs))).length ≤
          capLen := by
        simp only [pairWord_length]
        omega
      have hbudg' : 2 * (wordListEncode rest).length + (wordListEncode (done ++ rs)).length +
          rest.length * B + 1 ≤ capLen := by
        omega
      obtain ⟨restOut, qs', hloop, hq'⟩ := ih rest (done ++ rs)
        (by simp only [List.length_cons] at hcur; omega)
        hbudg' (fun u hu => hvalid u (List.Mem.tail _ hu))
      refine ⟨restOut, rs ++ qs', ?_, ?_⟩
      · simp only [iterLoop, fstWord_pairWord, sndWord_pairWord, hne, Bool.false_eq_true,
          ↓reduceIte]
        simp only [wordListEncode, fstWord_pairWord, sndWord_pairWord, happ]
        rw [List.take_of_length_le hfit, hloop, List.append_assoc]
      · intro r hr
        simp only [List.flatMap_cons, List.mem_append] at hr ⊢
        rcases hr with hr | hr
        · exact Or.inl (hqrs r hr)
        · exact Or.inr (hq' r hr)

private theorem exists_listEnv_queryCollector (p : OracleBoolProg) (env g : OracleWordProg)
    (hp : ∃ gp : OracleWordProg, ∀ (A : Oracle) (x : Word),
      ∃ qs : List Word, evalW A gp x = wordListEncode qs ∧ ∀ q ∈ queriesB A p x, q ∈ qs)
    (henv : ∃ genv : OracleWordProg, ∀ (A : Oracle) (x : Word),
      ∃ qs : List Word, evalW A genv x = wordListEncode qs ∧ ∀ q ∈ queriesW A env x, q ∈ qs)
    (hg : ∃ gg : OracleWordProg, ∀ (A : Oracle) (x : Word),
      ∃ qs : List Word, evalW A gg x = wordListEncode qs ∧ ∀ q ∈ queriesW A g x, q ∈ qs) :
    ∃ gOut : OracleWordProg, ∀ (A : Oracle) (x : Word),
      ∃ qs : List Word, evalW A gOut x = wordListEncode qs ∧
        ∀ q ∈ queriesW A env x ++ queriesW A g x ++
          (wordListDecode (evalW A g x)).flatMap
            (fun u => queriesB A p (pairWord (evalW A env x) u)), q ∈ qs := by
  obtain ⟨gp, hp⟩ := hp
  obtain ⟨genv, henv⟩ := henv
  obtain ⟨gg, hg⟩ := hg
  let argE := ((PolyEnv.const 2).mul (progBoundsW env).outEnv).add
    ((progBoundsW g).outEnv.add (PolyEnv.const 1))
  let gPE := (progBoundsW gp).outEnv.comp argE
  let capEnv := ((PolyEnv.const 2).mul (progBoundsW g).outEnv).add
    (((progBoundsW g).outEnv.mul gPE).add (PolyEnv.const 1))
  let stepProg : OracleWordProg :=
    .ite (.isEmpty (.fst (.snd .id))) (.snd .id)
      (.pair (.snd (.fst (.snd .id)))
        (.append (.snd (.snd .id))
          (.comp gp (.pair (.comp env (.fst .id)) (.fst (.fst (.snd .id)))))))
  let loopProg : OracleWordProg :=
    .snd (.iter g (.pair (.normList g) (.const []))
      (.polyPad capEnv.coeff capEnv.deg .id) stepProg)
  refine ⟨.append (.append genv gg) loopProg, fun A x => ?_⟩
  obtain ⟨qse, hee, hqe⟩ := henv A x
  obtain ⟨qsg, heg, hqg⟩ := hg A x
  have hoe := (oracleProg_poly_bounds_sound.1 env A x).1
  have hog := (oracleProg_poly_bounds_sound.1 g A x).1
  have hvalid : ∀ u ∈ wordListDecode (evalW A g x),
      ∃ rs : List Word,
        evalW A gp (pairWord (evalW A env x) u) = wordListEncode rs ∧
        (∀ r ∈ queriesB A p (pairWord (evalW A env x) u), r ∈ rs) ∧
        (wordListEncode rs).length ≤ gPE.eval x.length := by
    intro u hu
    obtain ⟨rs, hrs, hqrs⟩ := hp A (pairWord (evalW A env x) u)
    have hul : u.length ≤ (progBoundsW g).outEnv.eval x.length :=
      Nat.le_trans (mem_wordListDecode_length_le hu) hog
    have harg : (pairWord (evalW A env x) u).length ≤ argE.eval x.length := by
      have h1 := PolyEnv.eval_add_le (PolyEnv.eval_const_mul_le 2 hoe)
        (PolyEnv.eval_add_const_le hul)
      simp only [pairWord_length, argE]
      omega
    have hlen := (oracleProg_poly_bounds_sound.1 gp A (pairWord (evalW A env x) u)).1
    rw [hrs] at hlen
    exact ⟨rs, hrs, hqrs, Nat.le_trans hlen (PolyEnv.eval_comp_mono_le harg)⟩
  have hbudg : 2 * (wordListEncode (wordListDecode (evalW A g x))).length +
      (wordListEncode []).length + (wordListDecode (evalW A g x)).length * gPE.eval x.length +
      1 ≤ capEnv.eval x.length := by
    have hdl := Nat.le_trans (wordListDecode_length_le (evalW A g x)) hog
    have hdl' := Nat.le_trans (wordListEncode_decode_length_le (evalW A g x)) hog
    have htot := PolyEnv.eval_add_le (PolyEnv.eval_const_mul_le 2 hdl')
      (PolyEnv.eval_add_const_le (PolyEnv.eval_mul_le hdl (Nat.le_refl (gPE.eval x.length))))
    simp only [wordListEncode, List.length_nil, capEnv] at htot ⊢
    omega
  obtain ⟨restOut, qsl, hloop, hql⟩ := iterLoop_collect_list p gp A (evalW A env x)
    (capEnv.eval x.length) (gPE.eval x.length) (evalW A g x).length
    (wordListDecode (evalW A g x)) [] (wordListDecode_length_le _) hbudg hvalid
  have hloopEval : evalW A loopProg x = wordListEncode qsl := by
    simp only [loopProg, evalW, List.length_replicate, stepProg, evalB, fstWord_pairWord,
      sndWord_pairWord]
    change sndWord (iterLoop (evalW A g x).length (capEnv.eval x.length)
      (fun st => if (fstWord st).isEmpty then st
        else pairWord (sndWord (fstWord st))
          (sndWord st ++ evalW A gp (pairWord (evalW A env x) (fstWord (fstWord st)))))
      (pairWord (wordListEncode (wordListDecode (evalW A g x))) (wordListEncode []))) =
      wordListEncode qsl
    rw [hloop, sndWord_pairWord, List.nil_append]
  refine ⟨qse ++ qsg ++ qsl,
    by simp [evalW, hee, heg, hloopEval, wordListEncode_append], fun q hq => ?_⟩
  simp only [List.mem_append] at hq ⊢
  rcases hq with (hq | hq) | hq
  · exact Or.inl (Or.inl (hqe q hq))
  · exact Or.inl (Or.inr (hqg q hq))
  · exact Or.inr (hql q hq)

/-- Every `OracleWordProg` and `OracleBoolProg` has a deterministic polynomial-time query
collector `poolGen : OracleWordProg` outputting a valid `wordListEncode` containing every query
issued on input `x` under every oracle `A`. -/
theorem exists_queryCollector :
    (∀ w : OracleWordProg, ∃ g : OracleWordProg, ∀ (A : Oracle) (x : Word),
      (∃ qs : List Word, evalW A g x = wordListEncode qs ∧
        ∀ q ∈ queriesW A w x, q ∈ qs)) ∧
    (∀ p : OracleBoolProg, ∃ g : OracleWordProg, ∀ (A : Oracle) (x : Word),
      (∃ qs : List Word, evalW A g x = wordListEncode qs ∧
        ∀ q ∈ queriesB A p x, q ∈ qs)) :=
  ⟨goW, goB⟩
where
  goW (w : OracleWordProg) : ∃ g : OracleWordProg, ∀ (A : Oracle) (x : Word),
      ∃ qs : List Word, evalW A g x = wordListEncode qs ∧ ∀ q ∈ queriesW A w x, q ∈ qs := by
    cases w with
    | id | const _ =>
      exact ⟨.const [], fun _ _ => ⟨[], rfl, by simp [queriesW]⟩⟩
    | fst e | snd e | cons _ e | tail e | evenBits e | normList e
      | polyPad _ _ e | tallyPoolEnc _ _ e =>
      exact goW e
    | pair e₁ e₂ | append e₁ e₂ | takeLen e₁ e₂ =>
      obtain ⟨g₁, h₁⟩ := goW e₁
      obtain ⟨g₂, h₂⟩ := goW e₂
      refine ⟨.append g₁ g₂, fun A x => ?_⟩
      obtain ⟨qs₁, he₁, hq₁⟩ := h₁ A x
      obtain ⟨qs₂, he₂, hq₂⟩ := h₂ A x
      refine ⟨qs₁ ++ qs₂, by simp [evalW, he₁, he₂, wordListEncode_append], fun q hq => ?_⟩
      simp only [queriesW, List.mem_append] at hq ⊢
      exact hq.imp (hq₁ q) (hq₂ q)
    | zipCerts ep ea ec =>
      obtain ⟨gp, hp⟩ := goW ep
      obtain ⟨ga, ha⟩ := goW ea
      obtain ⟨gc, hc⟩ := goW ec
      refine ⟨.append (.append gp ga) gc, fun A x => ?_⟩
      obtain ⟨qsp, hep, hqp⟩ := hp A x
      obtain ⟨qsa, hea, hqa⟩ := ha A x
      obtain ⟨qsc, hec, hqc⟩ := hc A x
      refine ⟨qsp ++ qsa ++ qsc,
        by simp [evalW, hep, hea, hec, wordListEncode_append], fun q hq => ?_⟩
      simp only [queriesW, List.mem_append] at hq ⊢
      rcases hq with (hq | hq) | hq
      · exact Or.inl (Or.inl (hqp q hq))
      · exact Or.inl (Or.inr (hqa q hq))
      · exact Or.inr (hqc q hq)
    | ite c t f =>
      obtain ⟨gc, hc⟩ := goB c
      obtain ⟨gt, ht⟩ := goW t
      obtain ⟨gf, hf⟩ := goW f
      refine ⟨.append gc (.ite c gt gf), fun A x => ?_⟩
      obtain ⟨qsc, hec, hqc⟩ := hc A x
      cases hval : evalB A c x
      · obtain ⟨qsf, hef, hqf⟩ := hf A x
        refine ⟨qsc ++ qsf, by simp [evalW, hec, hef, hval, wordListEncode_append], fun q hq => ?_⟩
        simp only [queriesW, hval, Bool.false_eq_true, ↓reduceIte, List.mem_append] at hq ⊢
        exact hq.imp (hqc q) (hqf q)
      · obtain ⟨qst, het, hqt⟩ := ht A x
        refine ⟨qsc ++ qst, by simp [evalW, hec, het, hval, wordListEncode_append], fun q hq => ?_⟩
        simp only [queriesW, hval, ↓reduceIte, List.mem_append] at hq ⊢
        exact hq.imp (hqc q) (hqt q)
    | comp f g =>
      obtain ⟨gf, hf⟩ := goW f
      obtain ⟨gg, hg⟩ := goW g
      refine ⟨.append gg (.comp gf g), fun A x => ?_⟩
      obtain ⟨qsg, heg, hqg⟩ := hg A x
      obtain ⟨qsf, hef, hqf⟩ := hf A (evalW A g x)
      refine ⟨qsg ++ qsf, by simp [evalW, heg, hef, wordListEncode_append], fun q hq => ?_⟩
      simp only [queriesW, List.mem_append] at hq ⊢
      exact hq.imp (hqg q) (hqf q)
    | mapOracleList e =>
      obtain ⟨ge, he⟩ := goW e
      refine ⟨.append ge (.normList e), fun A x => ?_⟩
      obtain ⟨qse, hee, hqe⟩ := he A x
      refine ⟨qse ++ wordListDecode (evalW A e x),
        by simp [evalW, hee, wordListEncode_append], fun q hq => ?_⟩
      simp only [queriesW, List.mem_append] at hq ⊢
      exact hq.imp (hqe q) id
    | iter cnt base cap step =>
      obtain ⟨gcnt, hcnt⟩ := goW cnt
      obtain ⟨gbase, hbase⟩ := goW base
      obtain ⟨gcap, hcap⟩ := goW cap
      obtain ⟨gstep, hstep⟩ := goW step
      let outE := (progBoundsW base).outEnv.add (progBoundsW cap).outEnv
      let argE := (PolyEnv.linear 2).add outE
      let gStepE := (progBoundsW gstep).outEnv.comp argE
      let capEnv := ((progBoundsW cnt).outEnv.mul gStepE).add
        (((PolyEnv.const 2).mul outE).add (PolyEnv.const 1))
      let stepProg : OracleWordProg :=
        .pair
          (.takeLen (.comp step (.pair (.fst .id) (.fst (.snd .id)))) (.comp cap (.fst .id)))
          (.append (.snd (.snd .id)) (.comp gstep (.pair (.fst .id) (.fst (.snd .id)))))
      let loopProg : OracleWordProg :=
        .snd (.iter cnt (.pair base (.const [])) (.polyPad capEnv.coeff capEnv.deg .id) stepProg)
      refine ⟨.append (.append (.append gcnt gbase) gcap) loopProg, fun A x => ?_⟩
      obtain ⟨qsc, hec, hqc⟩ := hcnt A x
      obtain ⟨qsb, heb, hqb⟩ := hbase A x
      obtain ⟨qsk, hek, hqk⟩ := hcap A x
      have hoc := (oracleProg_poly_bounds_sound.1 cnt A x).1
      have hob := (oracleProg_poly_bounds_sound.1 base A x).1
      have hok := (oracleProg_poly_bounds_sound.1 cap A x).1
      have hob' : (evalW A base x).length ≤ outE.eval x.length :=
        Nat.le_trans hob (PolyEnv.eval_le_add_left _ _ _)
      have hok' : (evalW A cap x).length ≤ outE.eval x.length :=
        Nat.le_trans hok (PolyEnv.eval_le_add_right _ _ _)
      have hstep_ok : ∀ acc : Word, acc.length ≤ outE.eval x.length →
          ∃ rs : List Word,
            evalW A gstep (pairWord x acc) = wordListEncode rs ∧
            (∀ q ∈ queriesW A step (pairWord x acc), q ∈ rs) ∧
            (wordListEncode rs).length ≤ gStepE.eval x.length := by
        intro acc hacc
        obtain ⟨rs, hrs, hqrs⟩ := hstep A (pairWord x acc)
        have harg : (pairWord x acc).length ≤ argE.eval x.length := by
          have ha : 2 * (x.length + 1) + acc.length ≤ argE.eval x.length :=
            PolyEnv.eval_add_le (by simp [PolyEnv.eval_linear]) hacc
          simp only [pairWord_length]
          omega
        have hlen := (oracleProg_poly_bounds_sound.1 gstep A (pairWord x acc)).1
        rw [hrs] at hlen
        exact ⟨rs, hrs, hqrs, Nat.le_trans hlen (PolyEnv.eval_comp_mono_le harg)⟩
      have hbudg : (wordListEncode []).length +
          (evalW A cnt x).length * gStepE.eval x.length + 2 * outE.eval x.length + 1 ≤
          capEnv.eval x.length := by
        have htot := PolyEnv.eval_add_le
          (PolyEnv.eval_mul_le hoc (Nat.le_refl (gStepE.eval x.length)))
          (PolyEnv.eval_add_const_le (PolyEnv.eval_const_mul_le 2 (Nat.le_refl (outE.eval x.length))))
        simp only [wordListEncode, List.length_nil, capEnv] at htot ⊢
        omega
      obtain ⟨qsl, hloop, hql⟩ := iterLoop_collect_iter step gstep A x
        (evalW A cap x).length (capEnv.eval x.length) (outE.eval x.length) (gStepE.eval x.length)
        hok' hstep_ok (evalW A cnt x).length (evalW A base x) [] hob' hbudg
      have hloopEval : evalW A loopProg x = wordListEncode qsl := by
        simp only [loopProg, evalW, List.length_replicate, stepProg, fstWord_pairWord,
          sndWord_pairWord]
        change sndWord (iterLoop (evalW A cnt x).length (capEnv.eval x.length)
          (fun st => pairWord ((evalW A step (pairWord x (fstWord st))).take (evalW A cap x).length)
            (sndWord st ++ evalW A gstep (pairWord x (fstWord st))))
          (pairWord (evalW A base x) (wordListEncode []))) = wordListEncode qsl
        rw [hloop, sndWord_pairWord, List.nil_append]
      refine ⟨qsc ++ qsb ++ qsk ++ qsl,
        by simp [evalW, hec, heb, hek, hloopEval, wordListEncode_append], fun q hq => ?_⟩
      simp only [queriesW, List.mem_append] at hq ⊢
      rcases hq with ((hq | hq) | hq) | hq
      · exact Or.inl (Or.inl (Or.inl (hqc q hq)))
      · exact Or.inl (Or.inl (Or.inr (hqb q hq)))
      · exact Or.inl (Or.inr (hqk q hq))
      · exact Or.inr (hql q hq)
    | mapListEnv p env g =>
      exact exists_listEnv_queryCollector p env g (goB p) (goW env) (goW g)
  goB (p : OracleBoolProg) : ∃ g : OracleWordProg, ∀ (A : Oracle) (x : Word),
      ∃ qs : List Word, evalW A g x = wordListEncode qs ∧ ∀ q ∈ queriesB A p x, q ∈ qs := by
    cases p with
    | bConst _ =>
      exact ⟨.const [], fun _ _ => ⟨[], rfl, by simp [queriesB]⟩⟩
    | bNot q => exact goB q
    | bAnd q r | bOr q r =>
      obtain ⟨gq, hq⟩ := goB q
      obtain ⟨gr, hr⟩ := goB r
      refine ⟨.append gq gr, fun A x => ?_⟩
      obtain ⟨qsq, heq, hqq⟩ := hq A x
      obtain ⟨qsr, her, hqr⟩ := hr A x
      refine ⟨qsq ++ qsr, by simp [evalW, heq, her, wordListEncode_append], fun u hu => ?_⟩
      simp only [queriesB, List.mem_append] at hu ⊢
      exact hu.imp (hqq u) (hqr u)
    | bIte c t f =>
      obtain ⟨gc, hc⟩ := goB c
      obtain ⟨gt, ht⟩ := goB t
      obtain ⟨gf, hf⟩ := goB f
      refine ⟨.append gc (.ite c gt gf), fun A x => ?_⟩
      obtain ⟨qsc, hec, hqc⟩ := hc A x
      cases hval : evalB A c x
      · obtain ⟨qsf, hef, hqf⟩ := hf A x
        refine ⟨qsc ++ qsf, by simp [evalW, hec, hef, hval, wordListEncode_append], fun u hu => ?_⟩
        simp only [queriesB, hval, Bool.false_eq_true, ↓reduceIte, List.mem_append] at hu ⊢
        exact hu.imp (hqc u) (hqf u)
      · obtain ⟨qst, het, hqt⟩ := ht A x
        refine ⟨qsc ++ qst, by simp [evalW, hec, het, hval, wordListEncode_append], fun u hu => ?_⟩
        simp only [queriesB, hval, ↓reduceIte, List.mem_append] at hu ⊢
        exact hu.imp (hqc u) (hqt u)
    | headIsTrue e | isEmpty e | isTally e => exact goW e
    | eqWord e₁ e₂ | leLen e₁ e₂ =>
      obtain ⟨g₁, h₁⟩ := goW e₁
      obtain ⟨g₂, h₂⟩ := goW e₂
      refine ⟨.append g₁ g₂, fun A x => ?_⟩
      obtain ⟨qs₁, he₁, hq₁⟩ := h₁ A x
      obtain ⟨qs₂, he₂, hq₂⟩ := h₂ A x
      refine ⟨qs₁ ++ qs₂, by simp [evalW, he₁, he₂, wordListEncode_append], fun u hu => ?_⟩
      simp only [queriesB, List.mem_append] at hu ⊢
      exact hu.imp (hq₁ u) (hq₂ u)
    | poolLookup ep ea eq =>
      obtain ⟨gp, hp⟩ := goW ep
      obtain ⟨ga, ha⟩ := goW ea
      obtain ⟨gq, hq⟩ := goW eq
      refine ⟨.append (.append gp ga) gq, fun A x => ?_⟩
      obtain ⟨qsp, hep, hqp⟩ := hp A x
      obtain ⟨qsa, hea, hqa⟩ := ha A x
      obtain ⟨qsq, heq, hqq⟩ := hq A x
      refine ⟨qsp ++ qsa ++ qsq,
        by simp [evalW, hep, hea, heq, wordListEncode_append], fun u hu => ?_⟩
      simp only [queriesB, List.mem_append] at hu ⊢
      rcases hu with (hu | hu) | hu
      · exact Or.inl (Or.inl (hqp u hu))
      · exact Or.inl (Or.inr (hqa u hu))
      · exact Or.inr (hqq u hu)
    | allListEnv q env g =>
      exact exists_listEnv_queryCollector q env g (goB q) (goW env) (goW g)
    | query e =>
      obtain ⟨ge, he⟩ := goW e
      refine ⟨.append ge (.pair e (.const [])), fun A x => ?_⟩
      obtain ⟨qse, hee, hqe⟩ := he A x
      refine ⟨qse ++ [evalW A e x],
        by simp [evalW, hee, wordListEncode, wordListEncode_append], fun u hu => ?_⟩
      simp only [queriesB, List.mem_append, List.mem_singleton] at hu ⊢
      exact hu.imp (hqe u) id
    | bComp q g =>
      obtain ⟨gq, hq⟩ := goB q
      obtain ⟨gg, hg⟩ := goW g
      refine ⟨.append gg (.comp gq g), fun A x => ?_⟩
      obtain ⟨qsg, heg, hqg⟩ := hg A x
      obtain ⟨qsq, heq, hqq⟩ := hq A (evalW A g x)
      refine ⟨qsg ++ qsq, by simp [evalW, heg, heq, wordListEncode_append], fun u hu => ?_⟩
      simp only [queriesB, List.mem_append] at hu ⊢
      exact hu.imp (hqg u) (hqq u)

/-! ## Section 6: Machines, Complexity Classes, and Self-Reducibility -/

/-- Concrete nondeterministic polynomial-time oracle machine.
On input `x`, accepts iff there exists a witness `w` with `|w| ≤ wCoeff * (|x| + 1) ^ wDeg`
such that `evalB A verifier (pairWord x w) = true`. -/
structure NDetOracleMachine where
  wCoeff : Nat
  wDeg : Nat
  verifier : OracleBoolProg
  deriving DecidableEq

namespace NDetOracleMachine

/-- Witness length bound `wCoeff * (n + 1) ^ wDeg`. -/
def wBound (M : NDetOracleMachine) (n : Nat) : Nat := M.wCoeff * (n + 1) ^ M.wDeg

/-- Executable acceptance predicate of `M` relative to oracle `A`. -/
def accepts (M : NDetOracleMachine) (A : Oracle) (x : Word) : Bool :=
  (wordsUpTo (M.wBound x.length)).any (fun w => evalB A M.verifier (pairWord x w))

/-- Exact existential characterization of `M.accepts A x = true`. -/
theorem accepts_eq_true_iff (M : NDetOracleMachine) (A : Oracle) (x : Word) :
    M.accepts A x = true ↔
      ∃ w : Word, w.length ≤ M.wBound x.length ∧ evalB A M.verifier (pairWord x w) = true := by
  simp [accepts]

/-- Exact finite set of all oracle queries issued across ALL nondeterministic branches of `M` on
input `x` relative to oracle `A`. -/
def allTreeQueries (M : NDetOracleMachine) (A : Oracle) (x : Word) : Finset Word :=
  ((wordsUpTo (M.wBound x.length)).flatMap (fun w => queriesB A M.verifier (pairWord x w))).toFinset

/-- Membership characterization of `M.allTreeQueries A x`. -/
theorem mem_allTreeQueries_iff (M : NDetOracleMachine) (A : Oracle) (x q : Word) :
    q ∈ M.allTreeQueries A x ↔
      ∃ w : Word, w.length ≤ M.wBound x.length ∧ q ∈ queriesB A M.verifier (pairWord x w) := by
  simp [allTreeQueries]

end NDetOracleMachine

/-- Concrete alternating polynomial-time oracle machine (`APTIME^A = PSPACE^A`).
Alternates `dCoeff * (|x| + 1) ^ dDeg` single-bit existential/universal quantifier steps starting
with `startExist`, evaluating the clocked `OracleBoolProg` `leaf` on `pairWord x trace`. -/
structure AltPolyMachine where
  startExist : Bool
  dCoeff : Nat
  dDeg : Nat
  leaf : OracleBoolProg
  deriving DecidableEq

/-- Recursive alternating quantifier evaluation of depth `d` on bit-trace `acc`. -/
def altEval (A : Oracle) (leaf : OracleBoolProg) (x : Word) : Bool → Nat → Word → Bool
  | _, 0, acc => evalB A leaf (pairWord x acc)
  | true, d + 1, acc =>
    altEval A leaf x false d (acc ++ [false]) || altEval A leaf x false d (acc ++ [true])
  | false, d + 1, acc =>
    altEval A leaf x true d (acc ++ [false]) && altEval A leaf x true d (acc ++ [true])

/-- De Morgan complementation law for `altEval`. -/
theorem altEval_not (A : Oracle) (leaf : OracleBoolProg) (x : Word) :
    ∀ (mode : Bool) (d : Nat) (acc : Word),
      (!altEval A leaf x mode d acc) = altEval A (.bNot leaf) x (!mode) d acc
  | _, 0, acc => by simp [altEval, evalB]
  | true, d + 1, acc => by
    simp only [altEval, Bool.not_or, Bool.not_true, Bool.not_false, altEval_not A leaf x false d]
  | false, d + 1, acc => by
    simp only [altEval, Bool.not_and, Bool.not_false, Bool.not_true, altEval_not A leaf x true d]

/-- Congruence of `altEval` whenever two leaf evaluators agree on all traces of length
`acc.length + d`. -/
theorem altEval_congr {A₁ A₂ : Oracle} {l₁ l₂ : OracleBoolProg} {x : Word} :
    ∀ (mode : Bool) (d : Nat) (acc : Word),
      (∀ y : Word, y.length = acc.length + d →
        evalB A₁ l₁ (pairWord x y) = evalB A₂ l₂ (pairWord x y)) →
      altEval A₁ l₁ x mode d acc = altEval A₂ l₂ x mode d acc
  | _, 0, acc, h => h acc (by omega)
  | true, d + 1, acc, h => by
    simp only [altEval]
    rw [altEval_congr false d (acc ++ [false]) (fun y hy => h y (by simp at hy; omega)),
      altEval_congr false d (acc ++ [true]) (fun y hy => h y (by simp at hy; omega))]
  | false, d + 1, acc, h => by
    simp only [altEval]
    rw [altEval_congr true d (acc ++ [false]) (fun y hy => h y (by simp at hy; omega)),
      altEval_congr true d (acc ++ [true]) (fun y hy => h y (by simp at hy; omega))]

namespace AltPolyMachine

/-- Polynomial alternation depth bound `dCoeff * (n + 1) ^ dDeg`. -/
def dBound (M : AltPolyMachine) (n : Nat) : Nat := M.dCoeff * (n + 1) ^ M.dDeg

/-- Executable acceptance semantics of `AltPolyMachine` relative to oracle `A`. -/
def accepts (M : AltPolyMachine) (A : Oracle) (x : Word) : Bool :=
  altEval A M.leaf x M.startExist (M.dBound x.length) []

/-- Exact complement machine flipping `startExist` and negating `leaf`. -/
def compl (M : AltPolyMachine) : AltPolyMachine :=
  ⟨!M.startExist, M.dCoeff, M.dDeg, .bNot M.leaf⟩

/-- `M.compl` decides `langCompl (M.accepts A)`. -/
theorem compl_accepts (M : AltPolyMachine) (A : Oracle) (x : Word) :
    M.compl.accepts A x = !M.accepts A x :=
  (altEval_not A M.leaf x M.startExist (M.dBound x.length) []).symm

end AltPolyMachine

/-- Unrelativized `P`: decided by a syntactically oracle-free clocked `OracleBoolProg`. -/
def InP (L : Lang) : Prop :=
  ∃ p : OracleBoolProg, IsOracleFreeB p = true ∧ ∀ x : Word, evalB emptyOracle p x = L x

/-- Unrelativized `NP`: decided by an `NDetOracleMachine` with oracle-free verifier. -/
def InNP (L : Lang) : Prop :=
  ∃ M : NDetOracleMachine, IsOracleFreeB M.verifier = true ∧ ∀ x : Word, M.accepts emptyOracle x = L x

/-- Unrelativized `co-NP`: complement belongs to `InNP`. -/
def InCoNP (L : Lang) : Prop := InNP (langCompl L)

/-- Unrelativized `PSPACE` (`APTIME`): decided by an `AltPolyMachine` with oracle-free leaf. -/
def InPSPACE (L : Lang) : Prop :=
  ∃ M : AltPolyMachine, IsOracleFreeB M.leaf = true ∧ ∀ x : Word, M.accepts emptyOracle x = L x

/-- Relativized `P^A`: decided by a clocked `OracleBoolProg` with oracle `A`. -/
def InPRel (A : Oracle) (L : Lang) : Prop :=
  ∃ p : OracleBoolProg, ∀ x : Word, evalB A p x = L x

/-- Relativized `NP^A`: decided by an `NDetOracleMachine` with oracle `A`. -/
def InNPRel (A : Oracle) (L : Lang) : Prop :=
  ∃ M : NDetOracleMachine, ∀ x : Word, M.accepts A x = L x

/-- Relativized `co-NP^A`: complement belongs to `InNPRel A`. -/
def InCoNPRel (A : Oracle) (L : Lang) : Prop := InNPRel A (langCompl L)

/-- Relativized `PSPACE^A` (`APTIME^A`): decided by an `AltPolyMachine` with oracle `A`. -/
def InPSPACERel (A : Oracle) (L : Lang) : Prop :=
  ∃ M : AltPolyMachine, ∀ x : Word, M.accepts A x = L x

/-- Polynomial-time Turing self-reducibility (`IsSelfReducible L`): `L` is decided by an
`OracleBoolProg` with oracle `L` that queries ONLY strictly shorter strings `q.length < x.length`. -/
def IsSelfReducible (L : Lang) : Prop :=
  ∃ p : OracleBoolProg,
    (∀ x : Word, evalB L p x = L x) ∧
    (∀ x : Word, ∀ q ∈ queriesB L p x, q.length < x.length)

/-- Any self-reduction program `p` uniquely determines the language it self-reduces. -/
theorem isSelfReducible_unique {p : OracleBoolProg} {L₁ L₂ : Lang}
    (h1 : ∀ x, evalB L₁ p x = L₁ x)
    (hq1 : ∀ x, ∀ q ∈ queriesB L₁ p x, q.length < x.length)
    (h2 : ∀ x, evalB L₂ p x = L₂ x) :
    L₁ = L₂ := by
  funext x
  induction hlen : x.length using Nat.strong_induction_on generalizing x with
  | h n ih =>
    have hagree : ∀ q ∈ queriesB L₁ p x, L₂ q = L₁ q := by
      intro q hq
      have hlt : q.length < n := hlen ▸ hq1 x q hq
      exact (ih q.length hlt q rfl).symm
    have hev := (evalB_congr_queries hagree).1
    rw [h1 x, h2 x] at hev
    exact hev.symm

/-- Every language in `InP` is trivially self-reducible (making zero oracle queries). -/
theorem inP_imp_isSelfReducible {L : Lang} (hL : InP L) : IsSelfReducible L := by
  rcases hL with ⟨p, hof, hdec⟩
  refine ⟨p, fun x => ?_, fun x q hq => ?_⟩
  · rw [evalB_of_oracleFree hof L emptyOracle x, hdec x]
  · rw [queriesB_of_oracleFree hof L x] at hq
    simp at hq

/-! ## Section 7: Qualitative Oracle Operators & Structural Coincidences -/

/-- **Qualitative Operator 1 (`QualBoundedQ`):** Book–Long–Selman polynomial tree-wide query-pool
cardinality bound `|(M.allTreeQueries A x).card| ≤ c * (|x| + 1) ^ k`. -/
def QualBoundedQ (A : Oracle) (M : NDetOracleMachine) : Prop :=
  ∃ c k : Nat, ∀ x : Word, (M.allTreeQueries A x).card ≤ c * (x.length + 1) ^ k

/-- **Qualitative Operator 2 (`QualDetPool`):** Nondeterministic oracle queries on every branch of
`M` on `x` under `A` lie inside the query pool `wordListDecode (evalW A poolGen x)` generated by
the deterministic polynomial-time oracle word program `poolGen`. -/
def QualDetPool (A : Oracle) (poolGen : OracleWordProg) (M : NDetOracleMachine) : Prop :=
  ∀ x w : Word, w.length ≤ M.wBound x.length →
    ∀ q ∈ queriesB A M.verifier (pairWord x w), q ∈ wordListDecode (evalW A poolGen x)

/-- Deterministic query-pool constraint for alternating `PSPACE` oracle machines. -/
def QualDetPoolAlt (A : Oracle) (poolGen : OracleWordProg) (M : AltPolyMachine) : Prop :=
  ∀ x y : Word, y.length = M.dBound x.length →
    ∀ q ∈ queriesB A M.leaf (pairWord x y), q ∈ wordListDecode (evalW A poolGen x)

/-- **Qualitative Operator 3 (`QualNonAdaptive`):** Parallel non-adaptive truth-table oracle
access: an oracle-free `queryGen` produces a polynomial list of queries, answered in one parallel
round `map A`, followed by an oracle-free post-processor. -/
def QualNonAdaptive (queryGen : OracleWordProg) (A : Oracle) (x : Word) : Word :=
  pairWord x ((wordListDecode (evalW emptyOracle queryGen x)).map A)

/-- **Qualitative Operator 4 (`QualMonotoneQuery`):** Monotone (positive) oracle access: enlarging
the oracle `A ⊆ B` never flips acceptance from `true` to `false`. -/
def QualMonotoneQuery (p : OracleBoolProg) : Prop :=
  ∀ A B : Oracle, oracleSub A B → ∀ x : Word, evalB A p x = true → evalB B p x = true

/-- **Qualitative Operator 5 (`QualSparseOracle`):** Class restriction requiring the oracle `A` to
be polynomially sparse (`IsSparse A`). -/
def QualSparseOracle (A : Oracle) : Prop := IsSparse A

/-- **Qualitative Operator 6 (`QualSameOracleOnAccept`):** Accepting-path query-set invariance: all
accepting nondeterministic computations of `M` on `x` under `A` consult the exact same set of
oracle queries. -/
def QualSameOracleOnAccept (A : Oracle) (M : NDetOracleMachine) : Prop :=
  ∀ x w₁ w₂ : Word,
    w₁.length ≤ M.wBound x.length →
    w₂.length ≤ M.wBound x.length →
    evalB A M.verifier (pairWord x w₁) = true →
    evalB A M.verifier (pairWord x w₂) = true →
    (queriesB A M.verifier (pairWord x w₁)).toFinset =
      (queriesB A M.verifier (pairWord x w₂)).toFinset

/-- Non-adaptive parallel deterministic polynomial time (`P_{||}^A`). -/
def InPNonAdapt (A : Oracle) (L : Lang) : Prop :=
  ∃ (queryGen : OracleWordProg) (post : OracleBoolProg),
    IsOracleFreeW queryGen = true ∧ IsOracleFreeB post = true ∧
    ∀ x : Word, evalB emptyOracle post (QualNonAdaptive queryGen A x) = L x

/-- Non-adaptive parallel nondeterministic polynomial time (`NP_{||}^A`). -/
def InNPNonAdapt (A : Oracle) (L : Lang) : Prop :=
  ∃ (queryGen : OracleWordProg) (post : NDetOracleMachine),
    IsOracleFreeW queryGen = true ∧ IsOracleFreeB post.verifier = true ∧
    ∀ x : Word, post.accepts emptyOracle (QualNonAdaptive queryGen A x) = L x

/-- Complement of non-adaptive parallel `NP_{||}^A` (`co-NP_{||}^A`). -/
def InCoNPNonAdapt (A : Oracle) (L : Lang) : Prop := InNPNonAdapt A (langCompl L)

/-- Non-adaptive parallel `PSPACE_{||}^A` (`APTIME_{||}^A`). -/
def InPSPACENonAdapt (A : Oracle) (L : Lang) : Prop :=
  ∃ (queryGen : OracleWordProg) (post : AltPolyMachine),
    IsOracleFreeW queryGen = true ∧ IsOracleFreeB post.leaf = true ∧
    ∀ x : Word, post.accepts emptyOracle (QualNonAdaptive queryGen A x) = L x

/-- Deterministic-pool `P^A_{det-pool}` (`P_Q(A)`). -/
def InPDetPool (A : Oracle) (L : Lang) : Prop :=
  ∃ (p : OracleBoolProg) (poolGen : OracleWordProg),
    (∀ x : Word, evalB A p x = L x) ∧
    (∀ x : Word, ∀ q ∈ queriesB A p x, q ∈ wordListDecode (evalW A poolGen x))

/-- Deterministic-pool `NP^A_{det-pool}` (Book–Long–Selman `NP_Q(A)`). -/
def InNPDetPool (A : Oracle) (L : Lang) : Prop :=
  ∃ (M : NDetOracleMachine) (poolGen : OracleWordProg),
    (∀ x : Word, M.accepts A x = L x) ∧ QualDetPool A poolGen M

/-- Complement of deterministic-pool `NP^A_{det-pool}` (`co-NP^A_{det-pool}`). -/
def InCoNPDetPool (A : Oracle) (L : Lang) : Prop := InNPDetPool A (langCompl L)

/-- Deterministic-pool `PSPACE^A_{det-pool}` (`PSPACE_Q(A)`). -/
def InPSPACEDetPool (A : Oracle) (L : Lang) : Prop :=
  ∃ (M : AltPolyMachine) (poolGen : OracleWordProg),
    (∀ x : Word, M.accepts A x = L x) ∧ QualDetPoolAlt A poolGen M

/-- Query-pool-cardinality-bounded `NP_B(A)` (`QualBoundedQ`). -/
def InNPBoundedQ (A : Oracle) (L : Lang) : Prop :=
  ∃ M : NDetOracleMachine, (∀ x : Word, M.accepts A x = L x) ∧ QualBoundedQ A M

/-- Monotone positive oracle deterministic polynomial time (`P_+^A`). -/
def InPPos (A : Oracle) (L : Lang) : Prop :=
  ∃ p : OracleBoolProg, QualMonotoneQuery p ∧ ∀ x : Word, evalB A p x = L x

/-- Monotone positive oracle nondeterministic polynomial time (`NP_+^A`). -/
def InNPPos (A : Oracle) (L : Lang) : Prop :=
  ∃ M : NDetOracleMachine, QualMonotoneQuery M.verifier ∧ ∀ x : Word, M.accepts A x = L x

end PNP.BLS85
